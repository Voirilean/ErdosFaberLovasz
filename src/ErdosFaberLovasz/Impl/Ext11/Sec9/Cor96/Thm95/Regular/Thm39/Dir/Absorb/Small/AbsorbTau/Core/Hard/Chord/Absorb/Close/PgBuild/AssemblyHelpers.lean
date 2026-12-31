import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Params

/-!
# Degree-sum balance and `R`-pair density helpers for `Close/PgBuild`
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

section AssemblyHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_dOut_V1_eq_card_filter (F : Finset (V × V)) (V0 : Finset V) :
    ∑ v ∈ Finset.univ \ V0, dOut F v = (F.filter (fun a => a.1 ∉ V0)).card := by
  have h : (F.filter (fun a => a.1 ∉ V0)).card =
      ∑ v ∈ Finset.univ \ V0, ((F.filter (fun a => a.1 ∉ V0)).filter (fun a => a.1 = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ \ V0)]
    intro a ha; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  rw [h]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold dOut; congr 1; ext a; simp only [Finset.mem_filter]
  have hv0 : v ∉ V0 := (Finset.mem_sdiff.mp hv).2
  exact ⟨fun ⟨ha, h1⟩ => ⟨⟨ha, h1 ▸ hv0⟩, h1⟩, fun ⟨⟨ha, _⟩, h1⟩ => ⟨ha, h1⟩⟩

lemma sum_dIn_V1_eq_card_filter (F : Finset (V × V)) (V0 : Finset V) :
    ∑ v ∈ Finset.univ \ V0, dIn F v = (F.filter (fun a => a.2 ∉ V0)).card := by
  have h : (F.filter (fun a => a.2 ∉ V0)).card =
      ∑ v ∈ Finset.univ \ V0, ((F.filter (fun a => a.2 ∉ V0)).filter (fun a => a.2 = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ \ V0)]
    intro a ha; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  rw [h]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold dIn; congr 1; ext a; simp only [Finset.mem_filter]
  have hv0 : v ∉ V0 := (Finset.mem_sdiff.mp hv).2
  exact ⟨fun ⟨ha, h2⟩ => ⟨⟨ha, h2 ▸ hv0⟩, h2⟩, fun ⟨⟨ha, _⟩, h2⟩ => ⟨ha, h2⟩⟩

lemma noV0_arc_balance (F : Finset (V × V)) (V0 : Finset V)
    (hno : ∀ a ∈ F, a.1 ∉ V0 ∧ a.2 ∉ V0) :
    ∑ v ∈ Finset.univ \ V0, dOut F v = ∑ v ∈ Finset.univ \ V0, dIn F v := by
  rw [sum_dOut_V1_eq_card_filter, sum_dIn_V1_eq_card_filter]
  have h1 : F.filter (fun a => a.1 ∉ V0) = F := Finset.filter_true_of_mem fun a ha => (hno a ha).1
  have h2 : F.filter (fun a => a.2 ∉ V0) = F := Finset.filter_true_of_mem fun a ha => (hno a ha).2
  rw [h1, h2]

omit [Fintype V] in
lemma fullException_V1_balance (V0 : Finset V) (E : Finset (V × V)) (hE : FullException V0 E) :
    (E.filter (fun a => a.1 ∉ V0)).card = V0.card ∧
    (E.filter (fun a => a.2 ∉ V0)).card = V0.card := by
  constructor
  · have heq : E.filter (fun a => a.1 ∉ V0) = V0.biUnion (fun x => E.filter (fun a => a.2 = x)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, h1⟩
        rcases hE.incident a ha with h | h
        · exact (h1 h).elim
        · exact ⟨a.2, h, ha, rfl⟩
      · rintro ⟨x, hx, ha, rfl⟩
        exact ⟨ha, fun h1 => hE.cross a ha ⟨h1, hx⟩⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun x hx => hE.in_one x hx]; simp
    · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a h1 h2
      exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  · have heq : E.filter (fun a => a.2 ∉ V0) = V0.biUnion (fun x => E.filter (fun a => a.1 = x)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, h2⟩
        rcases hE.incident a ha with h | h
        · exact ⟨a.1, h, ha, rfl⟩
        · exact (h2 h).elim
      · rintro ⟨x, hx, ha, rfl⟩
        exact ⟨ha, fun h2 => hE.cross a ha ⟨hx, h2⟩⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun x hx => hE.out_one x hx]; simp
    · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a h1 h2
      exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma cb_all_balance {r_max K : ℕ} (V0 : Finset V) (CB : Fin r_max → Fin K → Finset (V × V))
    (hdisj : ∀ s1 s2 i1 i2, (s1, i1) ≠ (s2, i2) → Disjoint (CB s1 i1) (CB s2 i2))
    (hfull : ∀ s i, FullException V0 (CB s i)) :
    let CB_all := Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)
    ∑ v ∈ Finset.univ \ V0, dOut CB_all v = ∑ v ∈ Finset.univ \ V0, dIn CB_all v := by
  intro CB_all
  rw [sum_dOut_V1_eq_card_filter, sum_dIn_V1_eq_card_filter]
  have hCB_eq : CB_all = (Finset.univ : Finset (Fin r_max × Fin K)).biUnion (fun p => CB p.1 p.2) := by
    ext a; simp only [CB_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]
  rw [hCB_eq, Finset.filter_biUnion, Finset.filter_biUnion, Finset.card_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [(fullException_V1_balance V0 (CB p.1 p.2) (hfull p.1 p.2)).1,
        (fullException_V1_balance V0 (CB p.1 p.2) (hfull p.1 p.2)).2]
  · intro p1 _ p2 _ hne
    exact (hdisj p1.1 p2.1 p1.2 p2.2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro p1 _ p2 _ hne
    exact (hdisj p1.1 p2.1 p1.2 p2.2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
lemma cb_all_deg_le {r_max K : ℕ} (V0 : Finset V) (CB : Fin r_max → Fin K → Finset (V × V))
    (hvdisj : ∀ s v, v ∉ V0 → dOut (Finset.univ.biUnion (CB s)) v + dIn (Finset.univ.biUnion (CB s)) v ≤ 1)
    (v : V) (hv : v ∉ V0) :
    let CB_all := Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)
    dOut CB_all v ≤ r_max ∧ dIn CB_all v ≤ r_max := by
  intro CB_all
  constructor
  · calc dOut CB_all v = ((Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)).filter (fun a => a.1 = v)).card := rfl
      _ = (Finset.univ.biUnion fun s => (Finset.univ.biUnion (CB s)).filter (fun a => a.1 = v)).card := by
            rw [Finset.filter_biUnion]
      _ ≤ ∑ s : Fin r_max, dOut (Finset.univ.biUnion (CB s)) v := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin r_max, 1 := Finset.sum_le_sum fun s _ => by have := hvdisj s v hv; omega
      _ = r_max := by simp
  · calc dIn CB_all v = ((Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)).filter (fun a => a.2 = v)).card := rfl
      _ = (Finset.univ.biUnion fun s => (Finset.univ.biUnion (CB s)).filter (fun a => a.2 = v)).card := by
            rw [Finset.filter_biUnion]
      _ ≤ ∑ s : Fin r_max, dIn (Finset.univ.biUnion (CB s)) v := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin r_max, 1 := Finset.sum_le_sum fun s _ => by have := hvdisj s v hv; omega
      _ = r_max := by simp

omit [Fintype V] in
lemma dPrime_sdiff_Bc_R_dense {m : ℕ} {ε d : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hε : ε ≤ d / 1000) (hm : 0 < m)
    (D CA_chord Bc : Finset (V × V)) (A B : Finset V)
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (hCA : ∀ u ∈ A, (dOut CA_chord u : ℝ) ≤ (d ^ 2 / 100000) * (m : ℝ))
    (hBc : ∀ u ∈ A, (dOut Bc u : ℝ) ≤ (d ^ 2 / 100000) * (m : ℝ))
    (X Y : Finset V) (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hXc : (m : ℝ) / 5 ≤ (X.card : ℝ)) (hYc : (m : ℝ) / 5 ≤ (Y.card : ℝ)) :
    (3 / 4 : ℝ) * d * (X.card : ℝ) * (Y.card : ℝ) ≤
      (pairArcCard ((D \ CA_chord) \ Bc) X Y : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hεX : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by rw [hA]; nlinarith
  have hεY : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by rw [hB]; nlinarith
  have hdiff := hreg X Y hXA hYB hεX hεY
  have hXY_dens : d - ε ≤ pairDensity D X Y := by linarith [(abs_le.mp hdiff).2]
  have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) := mul_pos (by linarith) (by linarith)
  have hD_XY : (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (pairArcCard D X Y : ℝ) := by
    have := (le_div_iff₀ hXYpos).mp hXY_dens; linarith
  have hcov : D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ⊆
      ((D \ CA_chord) \ Bc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ∪
      CA_chord.filter (fun e => e.1 ∈ X) ∪ Bc.filter (fun e => e.1 ∈ X) := by
    intro e he; rcases Finset.mem_filter.mp he with ⟨heD, h1, h2⟩
    by_cases hBmem : e ∈ Bc
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBmem, h1⟩)
    · by_cases hCmem : e ∈ CA_chord
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hCmem, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, hCmem⟩, hBmem⟩, h1, h2⟩))
  have hCA_sum : (CA_chord.filter (fun e => e.1 ∈ X)).card = ∑ u ∈ X, dOut CA_chord u := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := X) (fun _ h => (Finset.mem_filter.mp h).2)]
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold dOut; congr 1; ext e; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hu⟩, h2⟩⟩
  have hBc_sum : (Bc.filter (fun e => e.1 ∈ X)).card = ∑ u ∈ X, dOut Bc u := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := X) (fun _ h => (Finset.mem_filter.mp h).2)]
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold dOut; congr 1; ext e; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hu⟩, h2⟩⟩
  have hle : pairArcCard D X Y ≤
      pairArcCard ((D \ CA_chord) \ Bc) X Y + (∑ u ∈ X, dOut CA_chord u) + (∑ u ∈ X, dOut Bc u) := by
    unfold pairArcCard
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le
      (((D \ CA_chord) \ Bc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ∪ CA_chord.filter (fun e => e.1 ∈ X))
      (Bc.filter (fun e => e.1 ∈ X))
    have h3 := Finset.card_union_le
      (((D \ CA_chord) \ Bc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y))
      (CA_chord.filter (fun e => e.1 ∈ X))
    omega
  have hleR : (pairArcCard D X Y : ℝ) ≤ (pairArcCard ((D \ CA_chord) \ Bc) X Y : ℝ) +
      (∑ u ∈ X, (dOut CA_chord u : ℝ)) + (∑ u ∈ X, (dOut Bc u : ℝ)) := by
    have : (pairArcCard D X Y : ℝ) ≤ (pairArcCard ((D \ CA_chord) \ Bc) X Y : ℝ) +
        ((∑ u ∈ X, dOut CA_chord u : ℕ) : ℝ) + ((∑ u ∈ X, dOut Bc u : ℕ) : ℝ) := by exact_mod_cast hle
    simpa [Nat.cast_sum] using this
  have hCA_le : ∑ u ∈ X, (dOut CA_chord u : ℝ) ≤ (X.card : ℝ) * ((d ^ 2 / 100000) * (m : ℝ)) :=
    (Finset.sum_le_sum fun u hu => hCA u (hXA hu)).trans (by simp)
  have hBc_le : ∑ u ∈ X, (dOut Bc u : ℝ) ≤ (X.card : ℝ) * ((d ^ 2 / 100000) * (m : ℝ)) :=
    (Finset.sum_le_sum fun u hu => hBc u (hXA hu)).trans (by simp)
  have hdsq : d ^ 2 ≤ d := by nlinarith only [hd, hd1]
  have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := by positivity
  have hY0 : (0 : ℝ) ≤ (Y.card : ℝ) := by positivity
  have hCA_b : (X.card : ℝ) * ((d ^ 2 / 100000) * (m : ℝ)) ≤ (d / 20000) * (X.card : ℝ) * (Y.card : ℝ) := by
    have h1 : (d ^ 2 / 100000) * (m : ℝ) ≤ (d / 20000) * (Y.card : ℝ) := by nlinarith only [hdsq, hd, hYc, hm0]
    nlinarith only [h1, hX0]
  have hloss : (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) - 2 * ((d / 20000) * (X.card : ℝ) * (Y.card : ℝ)) ≥
      (3 / 4 : ℝ) * d * (X.card : ℝ) * (Y.card : ℝ) := by
    have h2 : (3 / 4 : ℝ) * d + 2 * (d / 20000) ≤ d - ε := by linarith only [hd, hε]
    nlinarith only [h2, hXYpos]
  linarith only [hD_XY, hleR, hCA_le, hBc_le, hCA_b, hloss]

end AssemblyHelpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
