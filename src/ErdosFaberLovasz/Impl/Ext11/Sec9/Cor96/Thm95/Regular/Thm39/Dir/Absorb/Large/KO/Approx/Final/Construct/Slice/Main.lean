import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages

/-!
# Sections 5.9--5.10 of Osthus--Staden (corrected kits): `BalCert → ReadyCert`

Proves `ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages.SliceStageFix`.

Given a valid parameter tuple `P : S5Params` and a balanced certificate
`bal : BalCert V D r η P m_min` (with `m_min ≥ m0`), we:
1. Split each `(P.epsBal, P.β₁)`-superregular non-red cluster pair
   `pairPart (G_i \ R_i) (cl j) (cl (σ j))` via Lemma 3.7(ii) into
   edge-disjoint reserved arcs `H3pair j` of density `P.dH3` and
   remaining arcs `G'pair j` of density `P.β₂` (both with error `eps12 P.epsBal`).
2. Prove `StableSuperregular P.epsS P.dH3` on every pair `H3pair j` with
   deletion tolerance `P.β₁ * m / P.p` via Proposition 3.6(ii) (Claim 5.7).
3. Extract a bipartite subgraph `Hpair j ⊆ G'pair j` via the fixed Lemma 4.2
   (`Lemma42FixedStatement`, using `2 * P.α'_42 ≤ 1 - P.α_42` from `GoodS5Params`)
   whose out- and in-degrees complement the red degrees in `R_i` to `bal.kap`
   (using the balancing equation `(B2'')` = `hBal`).
4. Set `G_i^* = R_i ∪ ⋃_j Hpair j` and `H_{3,i} = ⋃_j H3pair j`, verify
   `bal.kap`-regularity of `G_i^*`, decompose `G_i^*` into `bal.kap`
   edge-disjoint 1-factors via `Proposition43FixedStatement` (deducing
   edge-disjointness directly from `Q u v ≤ 1` and `Q = ∑ F_i`), and
   package `ReadyCert D r η`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Slice.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma sum_filter_fst_eq (R : Finset (V × V)) (A : Finset V) :
    ∑ a : A, (R.filter (fun e => e.1 = (a : V))).card =
      (R.filter (fun e => e.1 ∈ A)).card := by
  classical
  rw [Finset.sum_coe_sort A (fun a => (R.filter (fun e => e.1 = a)).card)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, heR, rfl⟩
      exact ⟨heR, ha⟩
    · rintro ⟨heR, heA⟩
      exact ⟨e.1, heA, heR, rfl⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hea heb
    simp only [Finset.mem_filter] at hea heb
    exact hab (hea.2.symm.trans heb.2)

omit [Fintype V] in
private lemma sum_filter_snd_eq (R : Finset (V × V)) (B : Finset V) :
    ∑ b : B, (R.filter (fun e => e.2 = (b : V))).card =
      (R.filter (fun e => e.2 ∈ B)).card := by
  classical
  rw [Finset.sum_coe_sort B (fun b => (R.filter (fun e => e.2 = b)).card)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨b, hb, heR, rfl⟩
      exact ⟨heR, hb⟩
    · rintro ⟨heR, heB⟩
      exact ⟨e.2, heB, heR, rfl⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hea heb
    simp only [Finset.mem_filter] at hea heb
    exact hab (hea.2.symm.trans heb.2)

omit [Fintype V] in
private lemma dOut_eq_filter_card (G : Finset (V × V)) (x : V) :
    dOut G x = (G.filter (fun a => a.1 = x)).card := by
  rfl

omit [Fintype V] in
private lemma dIn_eq_filter_card (G : Finset (V × V)) (x : V) :
    dIn G x = (G.filter (fun a => a.2 = x)).card := by
  rfl

private lemma mdOut_indicator (G : Finset (V × V)) (x : V) :
    mdOut (fun u v => if (u, v) ∈ G then 1 else 0) x = dOut G x := by
  unfold mdOut dOut
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy, trivial⟩
  · intro y₁ _ y₂ _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨u, w⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨hG, rfl⟩
    exact ⟨w, by simpa using hG, rfl⟩

private lemma mdIn_indicator (G : Finset (V × V)) (x : V) :
    mdIn (fun u v => if (u, v) ∈ G then 1 else 0) x = dIn G x := by
  unfold mdIn dIn
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun y _ => (y, x)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy, trivial⟩
  · intro y₁ _ y₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨u, w⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨hG, rfl⟩
    exact ⟨u, by simpa using hG, rfl⟩

private lemma factor_decomp_of_regular (hP43 : Proposition43FixedStatement)
    (G : Finset (V × V)) (kap : ℕ)
    (hloop : IsLooplessDigraph G) (hreg : IsDigraphRegular G kap) :
    ∃ f : Fin kap → Finset (V × V),
      (∀ t, IsOneFactor (f t)) ∧
      (∀ t t', t ≠ t' → Disjoint (f t) (f t')) ∧
      (∀ a, a ∈ G ↔ ∃ t, a ∈ f t) := by
  classical
  let Q : MultiDigraph V := fun u v => if (u, v) ∈ G then 1 else 0
  have hQreg : ∀ x : V, mdOut Q x = kap ∧ mdIn Q x = kap := fun x => by
    rw [mdOut_indicator, mdIn_indicator]
    exact hreg x
  obtain ⟨F, hFfac, hFsum⟩ := hP43 Q kap hQreg
  let f : Fin kap → Finset (V × V) := fun t => Finset.univ.filter (fun a => F t a.1 a.2 = 1)
  have hF_le_one : ∀ (t : Fin kap) (u v : V), F t u v ≤ 1 := fun t u v => by
    have hle := (hFfac t).1 u v
    dsimp only [Q] at hle
    split_ifs at hle <;> omega
  have hf_sub : ∀ t : Fin kap, f t ⊆ G := by
    intro t a ha
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hle := (hFfac t).1 a.1 a.2
    dsimp only [Q] at hle
    by_contra hnot
    rw [if_neg hnot] at hle
    omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · intro x
      have hFt := (hFfac t).2 x
      have hF_eq_ind : ∀ u v, F t u v = if (u, v) ∈ f t then 1 else 0 := by
        intro u v
        have hle := hF_le_one t u v
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · exact h
        · omega
      have hout : mdOut (F t) x = dOut (f t) x := by
        rw [← mdOut_indicator (f t) x]
        unfold mdOut
        exact Finset.sum_congr rfl (fun y _ => hF_eq_ind x y)
      have hin : mdIn (F t) x = dIn (f t) x := by
        rw [← mdIn_indicator (f t) x]
        unfold mdIn
        exact Finset.sum_congr rfl (fun y _ => hF_eq_ind y x)
      exact ⟨hout.symm.trans hFt.1, hin.symm.trans hFt.2⟩
    · intro a ha
      exact hloop a (hf_sub t ha)
  · intro t t' htt'
    rw [Finset.disjoint_left]
    intro a hat hat'
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hat hat'
    have hsum_le : F t a.1 a.2 + F t' a.1 a.2 ≤ ∑ i : Fin kap, F i a.1 a.2 := by
      have hsub : ({t, t'} : Finset (Fin kap)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i : Fin kap => F i a.1 a.2) hsub
      simpa [Finset.sum_pair htt'] using this
    have hQ_le : Q a.1 a.2 ≤ 1 := by
      dsimp only [Q]
      split_ifs <;> omega
    have hsum_eq := hFsum a.1 a.2
    omega
  · intro a
    constructor
    · intro haG
      have hsum1 : ∑ t : Fin kap, F t a.1 a.2 = 1 := by
        have := hFsum a.1 a.2
        dsimp only [Q] at this
        rw [if_pos haG] at this
        exact this.symm
      by_contra hall
      push_neg at hall
      have hzero : ∀ t : Fin kap, F t a.1 a.2 = 0 := fun t => by
        have hle := hF_le_one t a.1 a.2
        have hne : F t a.1 a.2 ≠ 1 := by
          intro h1
          exact hall t (by simp [f, h1])
        omega
      have : ∑ t : Fin kap, F t a.1 a.2 = 0 := Finset.sum_eq_zero (fun t _ => hzero t)
      omega
    · rintro ⟨t, hat⟩
      exact hf_sub t hat

end Helpers

theorem slice_stage_fix : SliceStageFix := by
  intro hreg hflow _hmer _haux α τ' ν η P hα0 hα1 hτ'0 hτ'1 hν0 hντ hη0 hη1 hP
  obtain ⟨_, _, _, _, _, _, _, _,
    hp5, _hp_prime,
    _hγ0, _hγ1,
    hβ₁0, hβ₁1,
    hdH30, hdH31,
    hβ₂0, hβ₂1,
    hsum_le,
    hepsB0, hepsB1,
    h100_dH3, h100_β₂,
    heps12_le_p, hβ₁p_le_dH3,
    hepsS_eq, hepsS0, hepsS1, h100_epsS,
    hβ42_0, hβ42_1,
    hα'0, hα'1,
    hα42_0, hα42_half,
    h100_β42, h100_α', h100_α,
    _hεH20, _hεH21, _hdH20, _hdH21, _h100_H2,
    _hαR0, _hαR1, _hνR0, _hνRτ, _h100_τR⟩ := hP.1
  have hP36 : Proposition36Statement := hreg.2.2.1
  have hL37 : Lemma37Statement := hreg.2.2.2.1
  have hL42 : Lemma42FixedStatement := hflow.2.1
  have hP43 : Proposition43FixedStatement := hflow.2.2
  have heps12_0 : 0 < eps12 P.epsBal := Real.rpow_pos_of_pos hepsB0 _
  have heps12_1 : eps12 P.epsBal < 1 := by linarith
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by positivity
  have hβ₁p_pos : 0 < P.β₁ / (P.p : ℝ) := div_pos hβ₁0 hp_pos
  have hα42_1 : P.α_42 < 1 := by linarith
  have h2α'_le : 2 * P.α'_42 ≤ 1 - P.α_42 := by linarith
  -- Threshold from Lemma 3.7(ii) with K = 2, γ = ![P.dH3, P.β₂]
  let γ37 : Fin 2 → ℝ := fun k => if k.1 = 0 then P.dH3 else P.β₂
  have hγ37_pos : ∀ k : Fin 2, 0 < γ37 k := fun k => by
    fin_cases k <;> simp [γ37, hdH30, hβ₂0]
  have hγ37_sum : (∑ k : Fin 2, γ37 k) ≤ P.β₁ := by
    rw [Fin.sum_univ_two]
    simpa [γ37] using hsum_le
  have hγ37_le1 : ∀ k : Fin 2, γ37 k ≤ 1 := fun k => by
    fin_cases k <;> simp [γ37] <;> linarith
  have hγ37_100 : ∀ k : Fin 2, 100 * eps12 P.epsBal ≤ γ37 k := fun k => by
    fin_cases k <;> simp [γ37, h100_dH3, h100_β₂]
  obtain ⟨m0_37, _hm0_37, h37⟩ :=
    hL37 P.epsBal P.β₁ hepsB0 hepsB1 hβ₁0 hβ₁1.le 2 (by omega) γ37
      hγ37_pos hγ37_sum hγ37_le1 hγ37_100
  -- Threshold from Proposition 3.6(ii) with ε = eps12 P.epsBal, d = P.dH3, d' = P.β₁ / P.p
  obtain ⟨m0_36, _hm0_36, h36⟩ :=
    hP36 (eps12 P.epsBal) P.dH3 (P.β₁ / (P.p : ℝ))
      heps12_0 hβ₁p_pos heps12_le_p hβ₁p_le_dH3 hdH31
  -- Threshold from fixed Lemma 4.2 with ε = eps12 P.epsBal, β = P.β₂ - eps12 P.epsBal
  obtain ⟨m0_42, _hm0_42, h42⟩ :=
    hL42 (eps12 P.epsBal) (P.β₂ - eps12 P.epsBal) P.α'_42 P.α_42
      heps12_0 heps12_1 hβ42_0 hβ42_1 hα'0 hα'1 hα42_0 hα42_1
      h100_β42 h100_α' h100_α h2α'_le
  -- Threshold ensuring red degree ≤ bal.kap
  let c_gap : ℝ := ((1 - P.α_42) - P.α'_42) * (P.β₂ - eps12 P.epsBal)
  have hc_gap_pos : 0 < c_gap := by
    have h1 : 0 < (1 - P.α_42) - P.α'_42 := by linarith
    exact mul_pos h1 hβ42_0
  let m0_gap : ℕ := Nat.ceil (2 / c_gap) + 1
  refine ⟨max (max m0_37 m0_36) (max m0_42 m0_gap), ?_⟩
  intro m_min hm_min V _ _ D r hDloop bal
  have hm37 : m0_37 ≤ bal.m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hm_min bal.hm_min)
  have hm36 : m0_36 ≤ bal.m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hm_min bal.hm_min)
  have hm42 : m0_42 ≤ bal.m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hm_min bal.hm_min)
  have hmgap : m0_gap ≤ bal.m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hm_min bal.hm_min)
  have hred_le_kap :
      P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) ≤ (bal.kap : ℝ) := by
    have hm_ge_ceil : (2 / c_gap) ≤ (bal.m : ℝ) := by
      have h1 : (Nat.ceil (2 / c_gap) : ℝ) ≤ (bal.m : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hmgap
      exact le_trans (Nat.le_ceil _) h1
    have h2_le : 2 ≤ c_gap * (bal.m : ℝ) := by
      have := (div_le_iff₀ hc_gap_pos).mp hm_ge_ceil
      linarith
    have hkap_lo : (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) - 1 ≤ (bal.kap : ℝ) := by
      have := (abs_le.mp bal.hkap_approx).1
      linarith
    dsimp only [c_gap] at h2_le
    linarith
  have hm_pos : (0 : ℝ) < (bal.m : ℝ) := by
    have : 0 < bal.m := by have := bal.hm0; omega
    exact Nat.cast_pos.mpr this
  let redB : ℝ := P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ)
  have hredB_pos : 0 < redB := mul_pos (mul_pos hα'0 hβ42_0) hm_pos
  -- Build each ReadySlice and reserved H_{3,i} from bal.slices i
  have hslice_build : ∀ i : Fin bal.rp,
      ∃ (rs : ReadySlice D bal.kap bal.m P.p redB P.dH3 P.epsS) (H3i : Finset (V × V)),
        rs.G ⊆ (bal.slices i).G ∧
        H3i ⊆ (bal.slices i).G ∧
        Disjoint H3i rs.G ∧
        ∀ j : Fin rs.k,
          StableSuperregular P.epsS P.dH3
            (pairPart H3i (rs.cl j) (rs.cl (rs.σ j)))
            (rs.cl j) (rs.cl (rs.σ j))
            (P.β₁ * (bal.m : ℝ) / (P.p : ℝ)) := by
    intro i
    let S := bal.slices i
    -- Per-pair extraction of H3pair j and Hpair j
    have hpair_ex : ∀ j : Fin S.k,
        ∃ H3p Hp : Finset (V × V),
          H3p ⊆ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)) ∧
          Hp ⊆ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)) ∧
          Disjoint H3p Hp ∧
          IsSuperregular (eps12 P.epsBal) P.dH3 H3p (S.cl j) (S.cl (S.σ j)) ∧
          (∀ a : S.cl j, dOut Hp (a : V) = bal.kap - (S.R.filter (fun e => e.1 = (a : V))).card) ∧
          (∀ b : S.cl (S.σ j), dIn Hp (b : V) = bal.kap - (S.R.filter (fun e => e.2 = (b : V))).card) := by
      intro j
      have hdisjAB : Disjoint (S.cl j) (S.cl (S.σ j)) := S.hdisj j (S.σ j) (S.hσ j).symm
      have hmem_pair : ∀ a ∈ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)),
          a.1 ∈ S.cl j ∧ a.2 ∈ S.cl (S.σ j) := fun a ha => (Finset.mem_filter.mp ha).2
      obtain ⟨J, hJsub, hJdisj, hJsup⟩ :=
        (h37 bal.m hm37 (S.cl j) (S.cl (S.σ j)) (S.hcard j) (S.hcard (S.σ j)) hdisjAB
          (pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j))) hmem_pair).2 (S.hSup j)
      have hJ0sup : IsSuperregular (eps12 P.epsBal) P.dH3 (J 0) (S.cl j) (S.cl (S.σ j)) := by
        simpa [γ37] using hJsup 0
      have hJ1sup : IsSuperregular (eps12 P.epsBal) ((P.β₂ - eps12 P.epsBal) + eps12 P.epsBal)
          (J 1) (S.cl j) (S.cl (S.σ j)) := by
        have hEq : (P.β₂ - eps12 P.epsBal) + eps12 P.epsBal = P.β₂ := by ring
        rw [hEq]
        simpa [γ37] using hJsup 1
      have hJ1mem : ∀ a ∈ J 1, a.1 ∈ S.cl j ∧ a.2 ∈ S.cl (S.σ j) :=
        fun a ha => hmem_pair a (hJsub 1 ha)
      let mplus : S.cl j → ℕ := fun a => (S.R.filter (fun e => e.1 = (a : V))).card
      let mminus : S.cl (S.σ j) → ℕ := fun b => (S.R.filter (fun e => e.2 = (b : V))).card
      have hmplus_le : ∀ a : S.cl j,
          (mplus a : ℝ) ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) := by
        intro a
        have ha_nexc : (a : V) ∉ S.exc := by
          intro hmem
          exact (S.hcover (a : V)).mp hmem j a.2
        exact S.hDegOut (a : V) ha_nexc
      have hmminus_le : ∀ b : S.cl (S.σ j),
          (mminus b : ℝ) ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) := by
        intro b
        have hb_nexc : (b : V) ∉ S.exc := by
          intro hmem
          exact (S.hcover (b : V)).mp hmem (S.σ j) b.2
        exact S.hDegIn (b : V) hb_nexc
      have hsum_eq : ∑ a : S.cl j, mplus a = ∑ b : S.cl (S.σ j), mminus b := by
        rw [sum_filter_fst_eq, sum_filter_snd_eq]
        exact S.hBal j
      obtain ⟨Hp, hHp_sub, hHp_out, hHp_in⟩ :=
        h42 bal.m hm42 (S.cl j) (S.cl (S.σ j)) (J 1) (S.hcard j) (S.hcard (S.σ j)) hdisjAB
          hJ1mem hJ1sup bal.kap bal.hkap_approx mplus mminus hmplus_le hmminus_le hsum_eq
      refine ⟨J 0, Hp, hJsub 0, hHp_sub.trans (hJsub 1), ?_, hJ0sup, hHp_out, hHp_in⟩
      exact Finset.disjoint_of_subset_right hHp_sub (hJdisj 0 1 (by decide))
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
    have hGstar_sub_G : Gstar ⊆ S.G := by
      refine Finset.union_subset S.hRsub (hHp_sub_sdiff.trans Finset.sdiff_subset)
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
    have hGstar_reg : IsDigraphRegular Gstar bal.kap := by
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
        have hout : dOut Gstar v = bal.kap := by
          rw [dOut_eq_filter_card]
          dsimp only [Gstar]
          rw [Finset.filter_union, hno_out, Finset.union_empty]
          exact S.hExcOut v hv
        have hin : dIn Gstar v = bal.kap := by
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
        have hout : dOut Gstar v = bal.kap := by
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
          have hle_real : ((S.R.filter (fun a => a.1 = v)).card : ℝ) ≤ (bal.kap : ℝ) :=
            (S.hDegOut v hv).trans hred_le_kap
          have hle : (S.R.filter (fun a => a.1 = v)).card ≤ bal.kap := by exact_mod_cast hle_real
          omega
        have hin : dIn Gstar v = bal.kap := by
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
          have hle_real : ((S.R.filter (fun a => a.2 = v)).card : ℝ) ≤ (bal.kap : ℝ) :=
            (S.hDegIn v hv).trans hred_le_kap
          have hle : (S.R.filter (fun a => a.2 = v)).card ≤ bal.kap := by exact_mod_cast hle_real
          omega
        exact ⟨hout, hin⟩
    have hGstar_loop : IsLooplessDigraph Gstar := fun a ha =>
      hDloop a (S.hGsub (hGstar_sub_G ha))
    have hGstar_fac := factor_decomp_of_regular hP43 Gstar bal.kap hGstar_loop hGstar_reg
    have hGstar_red0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin S.k) (x : Fin ℓ → V),
        Function.Injective x ∧ (∀ j, x j ∈ S.exc) ∧
        (∀ i' : Fin S.k, ∃ j : Fin ℓ, i' ∈ permOrbit S.σ (c j)) ∧
        (∀ j : Fin ℓ,
          outTo Gstar (x j) ((permOrbit S.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion S.cl) = bal.kap ∧
          inFrom Gstar (x j) ((permOrbit S.σ (c j)).biUnion S.cl) = bal.kap) := by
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
    let rs : ReadySlice D bal.kap bal.m P.p redB P.dH3 P.epsS := {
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
    refine ⟨rs, H3i, hGstar_sub_G, hH3i_sub_G, hH3_disj_Gstar, ?_⟩
    intro j H' hH'sub hH'deg
    rw [hpair_H3i j] at hH'sub hH'deg
    have hdisjAB : Disjoint (S.cl j) (S.cl (S.σ j)) := S.hdisj j (S.σ j) (S.hσ j).symm
    have hH3mem : ∀ a ∈ H3pair j, a.1 ∈ S.cl j ∧ a.2 ∈ S.cl (S.σ j) :=
      fun a ha => (Finset.mem_filter.mp (hH3_sub j ha)).2
    have hdel : ∀ x : V,
        (((H3pair j).filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ H')).card : ℝ) ≤
          (P.β₁ / (P.p : ℝ)) * (bal.m : ℝ) := by
      intro x
      have hEqF : (H3pair j).filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ H') =
          (H3pair j).filter (fun a => a ∉ H' ∧ (a.1 = x ∨ a.2 = x)) := by
        ext a; simp only [Finset.mem_filter]; tauto
      rw [hEqF]
      have hring : (P.β₁ / (P.p : ℝ)) * (bal.m : ℝ) = P.β₁ * (bal.m : ℝ) / (P.p : ℝ) := by ring
      rw [hring]
      exact hH'deg x
    have hres := (h36 bal.m hm36 (S.cl j) (S.cl (S.σ j)) (S.cl j) (S.cl (S.σ j))
      (H3pair j) H' (S.hcard j) (S.hcard (S.σ j)) hdisjAB
      (Finset.Subset.refl _) (Finset.Subset.refl _)
      (by simp; positivity) (by simp; positivity)
      hH'sub hH3mem hdel).2 (hH3_sup j)
    rw [← hepsS_eq] at hres
    exact hres
  choose rs H3 hGsub_bal hH3sub_bal hH3_disj_own hH3_stable using hslice_build
  refine ⟨{
    rp := bal.rp
    kap := bal.kap
    hkap := bal.hkap
    m := bal.m
    hm0 := bal.hm0
    p := P.p
    hp5 := hp5
    β₁ := P.β₁
    hβ₁0 := hβ₁0
    hβ₁1 := hβ₁1
    redB := redB
    hredB := hredB_pos
    epsS := P.epsS
    heps0 := hepsS0
    heps1 := hepsS1
    dS := P.dH3
    hdS0 := hdH30
    hdS1 := hdH31
    htele := h100_epsS
    slices := rs
    hdisjSlices := fun i j hij =>
      Disjoint.mono (hGsub_bal i) (hGsub_bal j) (bal.hdisjSlices i j hij)
    H3 := H3
    hH3sub := fun i => (hH3sub_bal i).trans (bal.slices i).hGsub
    hH3disj := fun i j => by
      by_cases hij : i = j
      · subst hij; exact hH3_disj_own i
      · exact Disjoint.mono (hH3sub_bal i) (hGsub_bal j) (bal.hdisjSlices i j hij)
    hH3sup := fun i j _ _ _ _ => hH3_stable i j
    hcount := bal.hcount
    hcountle := bal.hcountle
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Slice.Main
