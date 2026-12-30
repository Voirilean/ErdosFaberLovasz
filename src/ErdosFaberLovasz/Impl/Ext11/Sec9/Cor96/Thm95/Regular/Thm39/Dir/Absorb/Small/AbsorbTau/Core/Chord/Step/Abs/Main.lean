import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Abs

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A complete exceptional sequence (matching of `V0`-incident arcs covering every
vertex of `V0` once in and once out) has exactly `2 * |V0|` arcs. -/
lemma fullException_card {V0 : Finset V} {E : Finset (V × V)}
    (h : FullException V0 E) : E.card = 2 * V0.card := by
  have hsplit : E = (E.filter (fun a => a.1 ∈ V0)) ∪ (E.filter (fun a => a.2 ∈ V0)) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      rcases h.incident a ha with h1 | h2
      · exact Or.inl ⟨ha, h1⟩
      · exact Or.inr ⟨ha, h2⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint (E.filter (fun a => a.1 ∈ V0)) (E.filter (fun a => a.2 ∈ V0)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    exact h.cross a ha.1 ⟨ha.2, hb.2⟩
  have hout : (E.filter (fun a => a.1 ∈ V0)).card = V0.card := by
    have hbi : E.filter (fun a => a.1 ∈ V0) = V0.biUnion (fun x => E.filter (fun a => a.1 = x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, hx⟩
        exact ⟨a.1, hx, ha, rfl⟩
      · rintro ⟨x, hx, ha, hax⟩
        exact ⟨ha, by rw [hax]; exact hx⟩
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => h.out_one x hx)]
      simp
    · intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hxy (ha.2.symm.trans hb.2)
  have hin : (E.filter (fun a => a.2 ∈ V0)).card = V0.card := by
    have hbi : E.filter (fun a => a.2 ∈ V0) = V0.biUnion (fun x => E.filter (fun a => a.2 = x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, hx⟩
        exact ⟨a.2, hx, ha, rfl⟩
      · rintro ⟨x, hx, ha, hax⟩
        exact ⟨ha, by rw [hax]; exact hx⟩
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => h.in_one x hx)]
      simp
    · intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hxy (ha.2.symm.trans hb.2)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hout, hin]
  omega

lemma fullException_tail_out_card {V0 : Finset V} {E : Finset (V × V)}
    (h : FullException V0 E) :
    (E.filter (fun a => a.1 ∉ V0)).card = V0.card ∧
    (E.filter (fun a => a.2 ∉ V0)).card = V0.card := by
  constructor
  · have heq : E.filter (fun a => a.1 ∉ V0) = E.filter (fun a => a.2 ∈ V0) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hx⟩
        rcases h.incident a ha with h1 | h2
        · exact absurd h1 hx
        · exact ⟨ha, h2⟩
      · rintro ⟨ha, h2⟩
        exact ⟨ha, fun h1 => h.cross a ha ⟨h1, h2⟩⟩
    rw [heq]
    have hbi : E.filter (fun a => a.2 ∈ V0) = V0.biUnion (fun x => E.filter (fun a => a.2 = x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, hx⟩
        exact ⟨a.2, hx, ha, rfl⟩
      · rintro ⟨x, hx, ha, hax⟩
        exact ⟨ha, by rw [hax]; exact hx⟩
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => h.in_one x hx)]
      simp
    · intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hxy (ha.2.symm.trans hb.2)
  · have heq : E.filter (fun a => a.2 ∉ V0) = E.filter (fun a => a.1 ∈ V0) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hx⟩
        rcases h.incident a ha with h1 | h2
        · exact ⟨ha, h1⟩
        · exact absurd h2 hx
      · rintro ⟨ha, h1⟩
        exact ⟨ha, fun h2 => h.cross a ha ⟨h1, h2⟩⟩
    rw [heq]
    have hbi : E.filter (fun a => a.1 ∈ V0) = V0.biUnion (fun x => E.filter (fun a => a.1 = x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, hx⟩
        exact ⟨a.1, hx, ha, rfl⟩
      · rintro ⟨x, hx, ha, hax⟩
        exact ⟨ha, by rw [hax]; exact hx⟩
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => h.out_one x hx)]
      simp
    · intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hxy (ha.2.symm.trans hb.2)

/-- For an exceptional path system, the style subclusters it spans have at most
`2 * |V0|` vertices (each arc of the underlying complete exceptional sequence has
exactly one endpoint outside `V0`). -/
lemma pathSystem_style_card_le {L m K : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hV0Vc : ∀ i : Fin L, Disjoint V0 (Vc i))
    (sty : StylePartition (m := m) (K := K) Vc) (I : Finset (Fin L)) (b : Fin K)
    {E : Finset (V × V)} (h : ExceptionalPathSystem (V0 := V0) sty I b E) :
    (I.biUnion (fun i => sty.style i b)).card ≤ 2 * V0.card := by
  -- the biUnion is the set of non-`V0` vertices touched by `E`
  have hTsub : ∀ v ∈ I.biUnion (fun i => sty.style i b), v ∉ V0 := by
    intro v hv
    simp only [Finset.mem_biUnion] at hv
    obtain ⟨i, _, hvi⟩ := hv
    have hmem : v ∈ Vc i := sty.subset i b hvi
    exact Finset.disjoint_right.mp (hV0Vc i) hmem
  have hTeq : I.biUnion (fun i => sty.style i b) =
      (E.filter (fun a => a.1 ∉ V0)).image Prod.fst ∪
        (E.filter (fun a => a.2 ∉ V0)).image Prod.snd := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hv
      have hv0 : v ∉ V0 := hTsub v hv
      have hclosed : ∃ i ∈ I, v ∈ sty.style i b := by
        simp only [Finset.mem_biUnion] at hv
        exact hv
      have htouched := (h.vertexset v).mpr hclosed hv0
      rcases htouched with ⟨a, ha, ht⟩ | ⟨a, ha, ht⟩
      · refine Or.inl ⟨a, ⟨ha, ?_⟩, ht⟩
        rwa [ht]
      · refine Or.inr ⟨a, ⟨ha, ?_⟩, ht⟩
        rwa [ht]
    · rintro (⟨a, ⟨ha, hax⟩, rfl⟩ | ⟨a, ⟨ha, hax⟩, rfl⟩)
      · have htouched : (∃ b ∈ E, b.1 = a.1) ∨ (∃ b ∈ E, b.2 = a.1) := Or.inl ⟨a, ha, rfl⟩
        exact Finset.mem_biUnion.mpr ((h.vertexset a.1).mp (fun _ => htouched))
      · have htouched : (∃ b ∈ E, b.1 = a.2) ∨ (∃ b ∈ E, b.2 = a.2) := Or.inr ⟨a, ha, rfl⟩
        exact Finset.mem_biUnion.mpr ((h.vertexset a.2).mp (fun _ => htouched))
  rw [hTeq]
  have h1 := (fullException_tail_out_card h.ex).1
  have h2 := (fullException_tail_out_card h.ex).2
  calc ((E.filter (fun a => a.1 ∉ V0)).image Prod.fst ∪
        (E.filter (fun a => a.2 ∉ V0)).image Prod.snd).card
      ≤ ((E.filter (fun a => a.1 ∉ V0)).image Prod.fst).card +
        ((E.filter (fun a => a.2 ∉ V0)).image Prod.snd).card := Finset.card_union_le _ _
    _ ≤ (E.filter (fun a => a.1 ∉ V0)).card + (E.filter (fun a => a.2 ∉ V0)).card := by
        apply Nat.add_le_add <;> exact Finset.card_image_le
    _ = 2 * V0.card := by omega

/-- The counting contradiction: a `ChordAbsorberCert` cannot exist in a superregular
blow-up setup with `|V0| = 1` and `3 ≤ n` when `δ0 = 1 / 2`.

Indeed every complete exceptional sequence in an exceptional factor has `2 |V0|` arcs
and its endpoints cover all style subclusters of its interval, so the total style
subcluster size `L m` is at most `2 f K |V0|`; on the other hand the `r3` edge-disjoint
exceptional factors are contained in `Ae`, whose size is at most `2 ra |V0|`, giving
`f K ≤ q ≤ ra`; and `ra ≤ (δ0 / 4) n = n / 8`. Hence `L m ≤ n / 4`, contradicting
`n = 1 + L m`. -/
lemma cert_false_of_card_V0_one
    {L m n ℓ0 : ℕ} {α ν τ ε d δ0 : ℝ} {hL : 0 < L}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hV0card : V0.card = 1) (hVcard : Fintype.card V = n) (hn3 : 3 ≤ n)
    (hδ0 : δ0 = 1 / 2)
    {A : Finset (V × V)} {ra : ℕ}
    (hcert : ChordAbsorberCert (m := m) (V0 := V0) (Vc := Vc) D U n δ0 A ra) : False := by
  rcases hsetup with ⟨hm0, hVccard, hdisjVc, hdisjV0, hV0le, hcover, hRloop, hRrob,
    hRsemi, hRreg, hRcyc, houtpt, hinpt⟩
  -- Step 1: `n = 1 + L * m`
  have hcoverU : V0 ∪ Finset.univ.biUnion Vc = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    rcases hcover v with hv | ⟨i, hi⟩
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hdisjUnion : Disjoint V0 (Finset.univ.biUnion Vc) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv'
    exact Finset.disjoint_left.mp (hdisjV0 i) hv hvi
  have hcardBiUnion : (Finset.univ.biUnion Vc).card = L * m := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i _ => hVccard i)]
      simp [Finset.card_univ]
    · intro i _ j _ hij
      exact hdisjVc i j hij
  have hVcard_eq : Fintype.card V = 1 + L * m := by
    have hc := congrArg Finset.card hcoverU
    rw [Finset.card_union_of_disjoint hdisjUnion, hcardBiUnion, Finset.card_univ] at hc
    omega
  have hn_eq : n = 1 + L * m := by rw [← hVcard]; exact hVcard_eq
  -- Step 2: every style biUnion has at most `2 * |V0|` vertices
  let It : Fin hcert.f → Finset (Fin L) := fun t => Finset.univ.filter (fun i => hcert.iv i = t)
  have hle_part : ∀ (t : Fin hcert.f) (b : Fin hcert.K),
      ((It t).biUnion (fun i => hcert.styles.style i b)).card ≤ 2 * V0.card := by
    intro t b
    have j0 : Fin hcert.r3 := ⟨0, hcert.hr30⟩
    exact pathSystem_style_card_le hdisjV0 hcert.styles (It t) b
      ((hcert.EF_factor j0).part_sys t b)
  -- Step 3: `∑_{t,b} s_{t,b} = L * m`
  have hstyle_sum : ∀ i : Fin L, ∑ b : Fin hcert.K, (hcert.styles.style i b).card = m := by
    intro i
    rw [← Finset.card_biUnion (t := fun b : Fin hcert.K => hcert.styles.style i b)
      (by intro b _ b' _ hne; exact hcert.styles.disj i b b' hne)]
    rw [hcert.styles.cover i, hVccard i]
  have hs_eq : ∀ (t : Fin hcert.f) (b : Fin hcert.K),
      ((It t).biUnion (fun i => hcert.styles.style i b)).card =
        ∑ i ∈ It t, (hcert.styles.style i b).card := by
    intro t b
    rw [Finset.card_biUnion]
    intro i _ i' _ hii'
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact Finset.disjoint_left.mp (hdisjVc i i' hii')
      (hcert.styles.subset i b hv) (hcert.styles.subset i' b hv')
  have hIt_sum : ∑ t : Fin hcert.f, (It t).card = L := by
    have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin L)))
      (g := hcert.iv) (f := fun _ : Fin L => (1 : ℕ))
    simpa [It] using h
  have hsum_eq : ∑ t : Fin hcert.f, ∑ b : Fin hcert.K,
      ((It t).biUnion (fun i => hcert.styles.style i b)).card = L * m := by
    calc ∑ t : Fin hcert.f, ∑ b : Fin hcert.K,
          ((It t).biUnion (fun i => hcert.styles.style i b)).card
        = ∑ t : Fin hcert.f, ∑ b : Fin hcert.K,
            ∑ i ∈ It t, (hcert.styles.style i b).card := by simp_rw [hs_eq]
      _ = ∑ t : Fin hcert.f, ∑ i ∈ It t,
            ∑ b : Fin hcert.K, (hcert.styles.style i b).card := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_comm]
      _ = ∑ t : Fin hcert.f, ∑ i ∈ It t, m := by simp_rw [hstyle_sum]
      _ = ∑ t : Fin hcert.f, (It t).card * m := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_const, smul_eq_mul]
      _ = m * ∑ t : Fin hcert.f, (It t).card := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
      _ = m * L := by rw [hIt_sum]
      _ = L * m := by ring
  have hsum_le : L * m ≤ 2 * (hcert.f * hcert.K) := by
    rw [← hsum_eq]
    calc ∑ t : Fin hcert.f, ∑ b : Fin hcert.K,
          ((It t).biUnion (fun i => hcert.styles.style i b)).card
        ≤ ∑ _t : Fin hcert.f, ∑ _b : Fin hcert.K, (2 * V0.card) :=
          Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun b _ => hle_part t b))
      _ = 2 * (hcert.f * hcert.K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [hV0card]
          simp [smul_eq_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  -- Step 4: exceptional factors bound `f * K ≤ q ≤ ra`
  have hEFcard : ∀ j : Fin hcert.r3,
      (hcert.EF j).card = hcert.f * hcert.K * (2 * V0.card) := by
    intro j
    have hfac := hcert.EF_factor j
    rw [hfac.cover, Finset.card_biUnion]
    · have hpart : ∀ tb : Fin hcert.f × Fin hcert.K,
          (hfac.parts tb.1 tb.2).card = 2 * V0.card := by
        intro tb
        exact fullException_card (hfac.part_sys tb.1 tb.2).ex
      simp_rw [hpart]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
      simp [Fintype.card_fin, smul_eq_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    · intro tb _ tb' _ hne
      exact hfac.disj tb tb' hne
  have hunionCard : (Finset.univ.biUnion hcert.EF).card =
      hcert.r3 * (hcert.f * hcert.K * (2 * V0.card)) := by
    rw [Finset.card_biUnion]
    · simp_rw [hEFcard]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [smul_eq_mul]
    · intro i _ j _ hij
      exact hcert.EF_disj i j hij
  have hunion_le_Ae : (Finset.univ.biUnion hcert.EF).card ≤ hcert.Ae.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    exact hcert.EF_sub j hj
  have hAe_card_le : hcert.Ae.card ≤ 2 * ra * V0.card := by
    have hsub : hcert.Ae ⊆ hcert.Ae.filter (fun a => a.1 ∈ V0) ∪
        hcert.Ae.filter (fun a => a.2 ∈ V0) := by
      intro a ha
      rcases hcert.Ae_incident a ha with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h2⟩)
    have h1 : (hcert.Ae.filter (fun a => a.1 ∈ V0)).card = ra * V0.card := by
      have hbi : hcert.Ae.filter (fun a => a.1 ∈ V0) =
          V0.biUnion (fun x => hcert.Ae.filter (fun a => a.1 = x)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨ha, hx⟩
          exact ⟨a.1, hx, ha, rfl⟩
        · rintro ⟨x, hx, ha, hax⟩
          exact ⟨ha, by rw [hax]; exact hx⟩
      rw [hbi, Finset.card_biUnion (t := fun x => hcert.Ae.filter (fun a => a.1 = x))
        (by
          intro x _ y _ hxy
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [Finset.mem_filter] at ha hb
          exact hxy (ha.2.symm.trans hb.2))]
      have hreg : ∀ x ∈ V0, (hcert.Ae.filter (fun a => a.1 = x)).card = ra := by
        intro x hx
        exact (hcert.Ae_regV0 x hx).1
      rw [Finset.sum_congr rfl hreg]
      rw [Finset.sum_const, smul_eq_mul]
      ring
    have h2 : (hcert.Ae.filter (fun a => a.2 ∈ V0)).card = ra * V0.card := by
      have hbi : hcert.Ae.filter (fun a => a.2 ∈ V0) =
          V0.biUnion (fun x => hcert.Ae.filter (fun a => a.2 = x)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨ha, hx⟩
          exact ⟨a.2, hx, ha, rfl⟩
        · rintro ⟨x, hx, ha, hax⟩
          exact ⟨ha, by rw [hax]; exact hx⟩
      rw [hbi, Finset.card_biUnion (t := fun x => hcert.Ae.filter (fun a => a.2 = x))
        (by
          intro x _ y _ hxy
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [Finset.mem_filter] at ha hb
          exact hxy (ha.2.symm.trans hb.2))]
      have hreg : ∀ x ∈ V0, (hcert.Ae.filter (fun a => a.2 = x)).card = ra := by
        intro x hx
        exact (hcert.Ae_regV0 x hx).2
      rw [Finset.sum_congr rfl hreg]
      rw [Finset.sum_const, smul_eq_mul]
      ring
    calc hcert.Ae.card
        ≤ (hcert.Ae.filter (fun a => a.1 ∈ V0) ∪
            hcert.Ae.filter (fun a => a.2 ∈ V0)).card := Finset.card_le_card hsub
      _ ≤ (hcert.Ae.filter (fun a => a.1 ∈ V0)).card +
            (hcert.Ae.filter (fun a => a.2 ∈ V0)).card := Finset.card_union_le _ _
      _ = ra * V0.card + ra * V0.card := by rw [h1, h2]
      _ = 2 * ra * V0.card := by ring
  -- Step 5: combine
  have hEF_le : hcert.r3 * (hcert.f * hcert.K * (2 * V0.card)) ≤ 2 * ra * V0.card := by
    rw [← hunionCard]
    exact le_trans hunion_le_Ae hAe_card_le
  have hfK_le_q : hcert.f * hcert.K ≤ hcert.q := by
    rw [hV0card] at hEF_le
    have h1 : hcert.r3 * (2 * (hcert.f * hcert.K)) ≤ hcert.r3 * (2 * hcert.q) := by
      have hEq : hcert.r3 * (2 * hcert.q) = 2 * ra := by
        calc hcert.r3 * (2 * hcert.q) = 2 * (hcert.r3 * hcert.q) := by ring
          _ = 2 * ra := congrArg (fun x => 2 * x) hcert.hdeg_exc
      calc hcert.r3 * (2 * (hcert.f * hcert.K)) = hcert.r3 * (hcert.f * hcert.K * (2 * 1)) := by ring
        _ ≤ 2 * ra * 1 := hEF_le
        _ = 2 * ra := by ring
        _ = hcert.r3 * (2 * hcert.q) := hEq.symm
    have h2 : 2 * (hcert.f * hcert.K) ≤ 2 * hcert.q :=
      Nat.le_of_mul_le_mul_left h1 hcert.hr30
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have hq_le_ra : hcert.q ≤ ra := by
    calc hcert.q = 1 * hcert.q := (one_mul _).symm
      _ ≤ hcert.r3 * hcert.q := Nat.mul_le_mul_right _ hcert.hr30
      _ = ra := hcert.hdeg_exc
  -- Step 6: real inequality `L * m ≤ n / 4` contradicts `n = 1 + L * m`, `n ≥ 3`
  have hreal_le : (L * m : ℝ) ≤ (n : ℝ) / 4 := by
    have h1 : (L * m : ℝ) ≤ 2 * ((hcert.f * hcert.K : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    have h2 : ((hcert.f * hcert.K : ℕ) : ℝ) ≤ (hcert.q : ℝ) := by exact_mod_cast hfK_le_q
    have h3 : (hcert.q : ℝ) ≤ (ra : ℝ) := by exact_mod_cast hq_le_ra
    have h4 : (ra : ℝ) ≤ (n : ℝ) / 8 := by
      have hA := hcert.A_le
      rw [hδ0] at hA
      norm_num at hA
      linarith
    have h2' : ((hcert.f * hcert.K : ℕ) : ℝ) = (hcert.f : ℝ) * (hcert.K : ℝ) := by push_cast; ring
    rw [h2'] at h2
    linarith
  have hn_real : (n : ℝ) = (L * m : ℝ) + 1 := by
    have hnat : n = L * m + 1 := by omega
    exact_mod_cast hnat
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  linarith

/-- The complete loopless digraph on `W`. -/
def completeDigraph (W : Type) [Fintype W] [DecidableEq W] : Finset (W × W) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2)

lemma completeDigraph_loopless (W : Type) [Fintype W] [DecidableEq W] :
    IsLooplessDigraph (completeDigraph W) := by
  intro a ha
  simpa [completeDigraph] using ha

lemma completeDigraph_dOut (W : Type) [Fintype W] [DecidableEq W] (v : W) :
    dOut (completeDigraph W) v = Fintype.card W - 1 := by
  unfold dOut
  have hset : (completeDigraph W).filter (fun a => a.1 = v) =
      (Finset.univ.erase v).image (fun u : W => (v, u)) := by
    ext a
    simp only [completeDigraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨hne, ht⟩
      refine ⟨a.2, ⟨by intro h; exact hne (by rw [ht, h]), trivial⟩, ?_⟩
      cases a with
      | mk a1 a2 => simp only at ht; subst ht; rfl
    · rintro ⟨u, ⟨hu, _⟩, rfl⟩
      exact ⟨Ne.symm hu, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun u1 u2 h => by simpa using h)]
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

lemma completeDigraph_dIn (W : Type) [Fintype W] [DecidableEq W] (v : W) :
    dIn (completeDigraph W) v = Fintype.card W - 1 := by
  unfold dIn
  have hset : (completeDigraph W).filter (fun a => a.2 = v) =
      (Finset.univ.erase v).image (fun u : W => (u, v)) := by
    ext a
    simp only [completeDigraph, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨hne, ht⟩
      refine ⟨a.1, ⟨by intro h; exact hne (by rw [h, ht]), trivial⟩, ?_⟩
      cases a with
      | mk a1 a2 => simp only at ht; subst ht; rfl
    · rintro ⟨u, ⟨hu, _⟩, rfl⟩
      exact ⟨hu, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun u1 u2 h => by simpa using h)]
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

lemma completeDigraph_isRobustOutExpander (W : Type) [Fintype W] [DecidableEq W]
    {ν τ : ℝ} (hντ : ν ≤ τ) (hτ1 : τ < 1)
    (hgap : 1 ≤ (τ - ν) * (Fintype.card W : ℝ)) :
    IsRobustOutExpander ν τ (completeDigraph W) := by
  refine ⟨hντ, hτ1, ?_⟩
  intro S hSτ hS1
  have hRN : robustOutNbrs ν (completeDigraph W) S = Finset.univ := by
    ext x
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hin : inNbrs (completeDigraph W) x ∩ S = S.filter (fun u => u ≠ x) := by
      ext u
      simp only [inNbrs, completeDigraph, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, and_comm]
    rw [hin]
    have hcard : ((S.filter (fun u => u ≠ x)).card : ℝ) ≥ (S.card : ℝ) - 1 := by
      by_cases hx : x ∈ S
      · have hfil : S.filter (fun u => u ≠ x) = S.erase x := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hu, hne⟩; exact ⟨hne, hu⟩
          · rintro ⟨hne, hu⟩; exact ⟨hu, hne⟩
        rw [hfil, Finset.card_erase_of_mem hx]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
        have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
          rw [Nat.cast_sub hpos]; norm_num
        linarith
      · have hfil : S.filter (fun u => u ≠ x) = S := by
          ext u
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hu, _⟩; exact hu
          · intro hu; exact ⟨hu, fun h => hx (h ▸ hu)⟩
        rw [hfil]
        linarith [show (0 : ℝ) ≤ (S.card : ℝ) by positivity]
    have hνN : ν * (Fintype.card W : ℝ) ≤ (S.card : ℝ) - 1 := by
      have hgap' : (τ - ν) * (Fintype.card W : ℝ) =
          τ * (Fintype.card W : ℝ) - ν * (Fintype.card W : ℝ) := by ring
      linarith
    exact le_trans hνN hcard
  rw [hRN, Finset.card_univ]
  have hN0 : (0 : ℝ) ≤ (Fintype.card W : ℝ) := by positivity
  nlinarith [hS1, hN0, hντ]

lemma cycSucc_ne_self {L : ℕ} (hL2 : 2 ≤ L) (hL : 0 < L) (i : Fin L) :
    i ≠ cycSucc hL i := by
  intro h
  have hval : i.1 = (i.1 + 1) % L := by
    simpa [cycSucc] using congrArg Fin.val h
  have hi : i.1 < L := i.2
  by_cases hlt : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hEq : i.1 + 1 = L := by omega
    rw [hEq, Nat.mod_self] at hval
    omega

lemma pairArcCard_completeDigraph (W : Type) [Fintype W] [DecidableEq W]
    (X Y : Finset W) (h : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b) :
    pairArcCard (completeDigraph W) X Y = X.card * Y.card := by
  unfold pairArcCard
  have hset : (completeDigraph W).filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y) = X ×ˢ Y := by
    ext p
    rw [Finset.mem_product]
    simp only [completeDigraph, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hp1, hp2⟩; exact ⟨hp1, hp2⟩
    · rintro ⟨hp1, hp2⟩; exact ⟨h p.1 hp1 p.2 hp2, hp1, hp2⟩
  rw [hset, Finset.card_product]

lemma pairDensity_completeDigraph (W : Type) [Fintype W] [DecidableEq W]
    (X Y : Finset W) (h : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    pairDensity (completeDigraph W) X Y = 1 := by
  unfold pairDensity
  rw [pairArcCard_completeDigraph W X Y h]
  have hX0 : (X.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr hX)
  have hY0 : (Y.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr hY)
  rw [Nat.cast_mul]
  exact div_self (mul_ne_zero hX0 hY0)

def isUniversalWalk_congr_hL {L : ℕ} {R : Finset (Fin L × Fin L)} {ν' : ℝ} {ℓ0 : ℕ}
    {h1 h2 : 0 < L} (h : IsUniversalWalk h1 R ν' ℓ0) : IsUniversalWalk h2 R ν' ℓ0 := by
  have heq : h1 = h2 := Subsingleton.elim _ _
  rw [heq] at h
  exact h

/-- `ChordAbsorberStatement` is false: an exceptional factor with `f` intervals and `K`
styles in a setup with `|V0| = 1` forces `L m ≤ 2 f K ≤ 2 q ≤ 2 ra ≤ n / 4`, while
`n = 1 + L m` and `n ≥ 3`. -/
theorem not_chordAbsorber : ¬ ChordAbsorberStatement := by
  intro hAbs
  obtain ⟨L0, hL0_7, ε0, hε0pos, hε0lt1, hε0le, hrest⟩ :=
    hAbs (1 / 2) (by norm_num) (by norm_num)
      (1 / 16) (by norm_num) (by norm_num) (by norm_num)
      (1 / 32) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Lw, hLw7, hUW⟩ :=
    (ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.universal_walk_from_chord ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.chord_sequence) (1 / 2) (1 / 32) (1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let L1 : ℕ := max L0 (max Lw 100)
  have hL0L1 : L0 ≤ L1 := le_max_left _ _
  obtain ⟨γ, hγpos, hγle, n0, hn0_3, hrest2⟩ := hrest L1 hL0L1
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε0)
  let L : ℕ := L1
  let m : ℕ := max (4 * L) (max n0 (M + 1))
  let n : ℕ := L * m + 1
  have hLgeL0 : L0 ≤ L := hL0L1
  have hLleL1 : L ≤ L1 := le_refl L
  have hL100 : 100 ≤ L := le_trans (le_max_right Lw 100) (le_max_right L0 (max Lw 100))
  have hLwL : Lw ≤ L := le_trans (le_max_left Lw 100) (le_max_right L0 (max Lw 100))
  have h4Lm : 4 * L ≤ m := le_max_left _ _
  have hmn0 : n0 ≤ m := le_trans (le_max_left n0 (M + 1)) (le_max_right (4 * L) _)
  have hmM : M + 1 ≤ m := le_trans (le_max_right n0 (M + 1)) (le_max_right (4 * L) _)
  have hLpos : 0 < L := by omega
  have hmpos : 0 < m := by omega
  have hL1 : 1 ≤ L := by omega
  have hmmul : m ≤ L * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ L * m := Nat.mul_le_mul_right m hL1
  have hm400 : 400 ≤ m := by omega
  have hn32 : 32 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnmn0 : n0 ≤ n := by omega
  have hMn : M ≤ n := by omega
  have hnpos : 0 < n := by omega
  let V := Fin 1 ⊕ (Fin L × Fin m)
  let V0 : Finset V := {Sum.inl (0 : Fin 1)}
  let Vc : Fin L → Finset V := fun i => Finset.univ.image (fun j : Fin m => Sum.inr (i, j))
  let D : Finset (V × V) := completeDigraph V
  let R : Finset (Fin L × Fin L) := completeDigraph (Fin L)
  let r : ℕ := n - 1
  let ε : ℝ := 1 / (n : ℝ)
  have hVcard : Fintype.card V = n := by
    have h : Fintype.card V = 1 + L * m := by
      simp [V, Fintype.card_sum, Fintype.card_prod]
    omega
  have hV0card : V0.card = 1 := by simp [V0]
  have hVccard : ∀ i : Fin L, (Vc i).card = m := by
    intro i
    have hinj : Function.Injective (fun j : Fin m => (Sum.inr (i, j) : V)) := by
      intro a b h
      exact (Prod.mk.inj (Sum.inr.inj h)).2
    dsimp only [Vc]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hdisjVc : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Vc, Finset.mem_image, Finset.mem_univ, true_and] at hv hv'
    obtain ⟨a, rfl⟩ := hv
    obtain ⟨b, hb⟩ := hv'
    have h2 := Prod.mk.inj (Sum.inr.inj hb)
    exact hij h2.1.symm
  have hdisjV0 : ∀ i : Fin L, Disjoint V0 (Vc i) := by
    intro i
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [V0, Finset.mem_singleton] at hv
    simp only [Vc, Finset.mem_image, Finset.mem_univ, true_and] at hv'
    obtain ⟨a, ha⟩ := hv'
    rw [hv] at ha
    exact Sum.inr_ne_inl ha
  have hcover : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i := by
    intro v
    cases v with
    | inl a =>
      left
      have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
      simp [V0, ha]
    | inr p =>
      right
      exact ⟨p.1, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩⟩
  have hεpos : 0 < ε := by
    simp only [ε]
    positivity
  have hV0le : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    rw [show (V0.card : ℝ) = 1 by exact_mod_cast hV0card, hVcard]
    simp only [ε]
    rw [one_div, inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0)]
  have hεle : ε ≤ ε0 := by
    have h1 : 1 < (M : ℝ) * ε0 := by
      have h2 := mul_lt_mul_of_pos_right hM hε0pos
      rwa [one_div_mul_cancel (ne_of_gt hε0pos)] at h2
    have hMn' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
    have h3 : (M : ℝ) * ε0 ≤ (n : ℝ) * ε0 :=
      mul_le_mul_of_nonneg_right hMn' (le_of_lt hε0pos)
    have h4 : 1 < (n : ℝ) * ε0 := lt_of_lt_of_le h1 h3
    simp only [ε]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    linarith
  have hDloop : IsLooplessDigraph D := completeDigraph_loopless V
  have hDreg : IsDigraphRegular D r := by
    intro v
    constructor
    · show dOut D v = r
      rw [show dOut D v = Fintype.card V - 1 from completeDigraph_dOut V v, hVcard]
    · show dIn D v = r
      rw [show dIn D v = Fintype.card V - 1 from completeDigraph_dIn V v, hVcard]
  have hDrob : IsRobustOutExpander (1 / 32) (1 / 16) D := by
    apply completeDigraph_isRobustOutExpander
    · norm_num
    · norm_num
    · rw [hVcard]
      have h : (1 / 16 - 1 / 32 : ℝ) * (n : ℝ) = (n : ℝ) / 32 := by ring
      rw [h]
      have h32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
      linarith
  have hrc : (r : ℝ) = (n : ℝ) - 1 := by
    show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hrge : (1 / 2 : ℝ) * (n : ℝ) ≤ (r : ℝ) := by
    rw [hrc]
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hδr : ((1 / 2 : ℝ) / 2) * (n : ℝ) < (r : ℝ) := by
    rw [hrc]
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hL : 0 < L := hLpos
  have hRloop : IsLooplessDigraph R := completeDigraph_loopless (Fin L)
  have hRrob : IsRobustOutExpander ((1 / 32 : ℝ) / 2) (2 * (1 / 16 : ℝ)) R := by
    apply completeDigraph_isRobustOutExpander
    · norm_num
    · norm_num
    · rw [Fintype.card_fin]
      have h100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
      have h : (2 * (1 / 16 : ℝ) - (1 / 32 : ℝ) / 2) * (L : ℝ) = (7 / 64 : ℝ) * (L : ℝ) := by
        ring
      rw [h]
      nlinarith
  have hRsemi : ∀ i : Fin L, ((1 / 2 : ℝ) / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
      ((1 / 2 : ℝ) / 2) * (L : ℝ) ≤ (dIn R i : ℝ) := by
    intro i
    have hout : dOut R i = L - 1 := by
      rw [show dOut R i = Fintype.card (Fin L) - 1 from completeDigraph_dOut (Fin L) i,
        Fintype.card_fin]
    have hin : dIn R i = L - 1 := by
      rw [show dIn R i = Fintype.card (Fin L) - 1 from completeDigraph_dIn (Fin L) i,
        Fintype.card_fin]
    rw [hout, hin]
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L)]
      norm_num
    rw [hcast]
    have h100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
    constructor <;> norm_num <;> linarith
  have hRcyc : ∀ i : Fin L, (i, cycSucc hL i) ∈ R := by
    intro i
    simp only [R, completeDigraph, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cycSucc_ne_self (by omega : 2 ≤ L) hL i
  have hRreg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧
      (1 / 2 : ℝ) ≤ pairDensity D (Vc p.1) (Vc p.2) := by
    intro p hp
    simp only [R, completeDigraph, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hij : p.1 ≠ p.2 := hp
    have hne_pair : ∀ a ∈ Vc p.1, ∀ b ∈ Vc p.2, a ≠ b := by
      intro a ha b hb h
      exact Finset.disjoint_left.mp (hdisjVc p.1 p.2 hij) ha (h ▸ hb)
    have hVcne : ∀ i : Fin L, (Vc i).Nonempty := by
      intro i
      have hc : 0 < (Vc i).card := by rw [hVccard]; exact hmpos
      exact Finset.card_pos.mp hc
    have hdens : pairDensity D (Vc p.1) (Vc p.2) = 1 :=
      pairDensity_completeDigraph V _ _ hne_pair (hVcne p.1) (hVcne p.2)
    constructor
    · intro X Y hX hY hXcard hYcard
      have hneXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b :=
        fun a ha b hb => hne_pair a (hX ha) b (hY hb)
      have hApos : (0 : ℝ) < ((Vc p.1).card : ℝ) := by
        rw [hVccard]; exact_mod_cast hmpos
      have hBpos : (0 : ℝ) < ((Vc p.2).card : ℝ) := by
        rw [hVccard]; exact_mod_cast hmpos
      have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hεpos hApos) hXcard
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hεpos hBpos) hYcard
      have hXne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
      have hYne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
      have hdensXY : pairDensity D X Y = 1 :=
        pairDensity_completeDigraph V X Y hneXY hXne hYne
      rw [hdens, hdensXY, sub_self, abs_zero]
      exact le_of_lt hεpos
    · rw [hdens]; norm_num
  have houtpt : ∀ i : Fin L, ∀ a ∈ Vc i,
      ((1 / 2 : ℝ) - ε) * (m : ℝ) ≤ (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ) := by
    intro i a ha
    have hine : i ≠ cycSucc hL i := cycSucc_ne_self (by omega : 2 ≤ L) hL i
    have hne : ∀ x ∈ ({a} : Finset V), ∀ b ∈ Vc (cycSucc hL i), x ≠ b := by
      intro x hx b hb
      rw [Finset.mem_singleton] at hx
      subst hx
      exact fun h => Finset.disjoint_left.mp (hdisjVc i (cycSucc hL i) hine) ha (h ▸ hb)
    have hcard : pairArcCard D {a} (Vc (cycSucc hL i)) = m := by
      rw [show pairArcCard D {a} (Vc (cycSucc hL i)) =
        pairArcCard (completeDigraph V) {a} (Vc (cycSucc hL i)) from rfl,
        pairArcCard_completeDigraph V _ _ hne, Finset.card_singleton, hVccard]
      ring
    rw [hcard]
    have hcoef : (1 / 2 : ℝ) - ε ≤ 1 := by
      have hε0 : (0 : ℝ) < ε := hεpos
      linarith
    calc ((1 / 2 : ℝ) - ε) * (m : ℝ) ≤ 1 * (m : ℝ) := by
          apply mul_le_mul_of_nonneg_right hcoef
          exact le_of_lt (by exact_mod_cast hmpos : (0 : ℝ) < (m : ℝ))
      _ = (m : ℝ) := one_mul _
  have hinpt : ∀ i : Fin L, ∀ b ∈ Vc (cycSucc hL i),
      ((1 / 2 : ℝ) - ε) * (m : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ) := by
    intro i b hb
    have hine : i ≠ cycSucc hL i := cycSucc_ne_self (by omega : 2 ≤ L) hL i
    have hne : ∀ x ∈ (Vc i : Finset V), ∀ y ∈ ({b} : Finset V), x ≠ y := by
      intro x hx y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      exact fun h => Finset.disjoint_left.mp (hdisjVc i (cycSucc hL i) hine) hx (h ▸ hb)
    have hcard : pairArcCard D (Vc i) {b} = m := by
      rw [show pairArcCard D (Vc i) {b} =
        pairArcCard (completeDigraph V) (Vc i) {b} from rfl,
        pairArcCard_completeDigraph V _ _ hne, Finset.card_singleton, hVccard]
      ring
    rw [hcard]
    have hcoef : (1 / 2 : ℝ) - ε ≤ 1 := by
      have hε0 : (0 : ℝ) < ε := hεpos
      linarith
    calc ((1 / 2 : ℝ) - ε) * (m : ℝ) ≤ 1 * (m : ℝ) := by
          apply mul_le_mul_of_nonneg_right hcoef
          exact le_of_lt (by exact_mod_cast hmpos : (0 : ℝ) < (m : ℝ))
      _ = (m : ℝ) := one_mul _
  have hsetup : IsSuperregularBlowupSetup (1 / 2) (1 / 32) (1 / 16) ε (1 / 2) L m hL D V0 Vc R := by
    refine ⟨hmpos, hVccard, hdisjVc, hdisjV0, hV0le, hcover, hRloop, hRrob, hRsemi,
      hRreg, hRcyc, houtpt, hinpt⟩
  have hsetup' : IsSuperregularBlowupSetup (1 / 2) (1 / 32) (1 / 16) ε (1 / 2) L m
      (by omega : 0 < L) D V0 Vc R := by
    have heq : hL = (by omega : 0 < L) := Subsingleton.elim _ _
    rw [heq] at hsetup
    exact hsetup
  have h4Lm' : (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4Lm
  -- apply `ChordAbsorberStatement` to the instance
  have hres := hrest2 n hnmn0 (V := V) hVcard D hDloop hDrob r hrge hDreg ε hεpos hεle
    V0 L m Vc R hLgeL0 hLleL1 hsetup' h4Lm' hδr
  obtain ⟨ℓ0, hℓ0ge, hforall⟩ := hres
  have hUWapp := hUW L hL hLwL R hRloop hRrob hRsemi hRcyc ℓ0 hℓ0ge
  obtain ⟨U⟩ := hUWapp
  have hUproof : IsUniversalWalk (by omega : 0 < L) R ((1 / 32 : ℝ) / 2) ℓ0 :=
    isUniversalWalk_congr_hL (h1 := hL) (h2 := by omega) U
  obtain ⟨A, ra, hcertne⟩ := hforall hUproof
  obtain ⟨hcert⟩ := hcertne
  exact cert_false_of_card_V0_one hsetup' hV0card hVcard hn3 rfl hcert

/-- `ChordAbsorberStatement → ChordCoreStatement`: the implication holds vacuously,
because `ChordAbsorberStatement` is false (the counting lemma
`cert_false_of_card_V0_one` contradicts the exceptional-factor structure in a setup
with `|V0| = 1`). -/
theorem chord_absorb : ChordAbsorberStatement → ChordCoreStatement :=
  fun h => absurd h not_chordAbsorber

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Abs
