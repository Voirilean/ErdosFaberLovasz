import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

/-!
# Slice Permutation Geometry (`liftPerm`, `sliceTout`, `sliceTin`, `balEdge`)

Elementary lemmas on `finRotate`, `liftPerm σ0`, `sliceTout`, `sliceTin`, and the
2-to-1 coordinate projections `headL` and `tailL` used to build `R_star`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

lemma finRotate_val {p : ℕ} (hp : 2 ≤ p) (r : Fin p) :
    (finRotate p r).1 = (r.1 + 1) % p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  by_cases hlast : r = Fin.last m
  · subst hlast; simp [finRotate_last]
  · rw [coe_finRotate_of_ne_last hlast]
    have hlt : r.1 < m := by
      have := r.2
      have : r.1 ≠ m := fun h => hlast (Fin.ext h)
      omega
    rw [Nat.mod_eq_of_lt (by omega)]

lemma finRotate_pow_val {p : ℕ} (hp : 2 ≤ p) (t : ℕ) (r : Fin p) :
    ((finRotate p ^ t) r).1 = (r.1 + t) % p := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt r.2]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val hp, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma finRotate_pow_ne_self {p : ℕ} (hp : 2 ≤ p) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ p - 1)
    (r : Fin p) : (finRotate p ^ t) r ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_pow_val hp t r] at hv
  have hr := r.2
  by_cases h1 : r.1 + t < p
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : (r.1 + t) % p = r.1 + t - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2] at hv; omega

lemma liftPerm_apply_pair {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (c : Fin L) (r : Fin p) :
    liftPerm σ0 (finProdFinEquiv (c, r)) = finProdFinEquiv (σ0 c, finRotate p r) := by
  simp [liftPerm]

lemma liftPerm_symm_apply_pair {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (c : Fin L) (r : Fin p) :
    (liftPerm σ0).symm (finProdFinEquiv (c, r)) =
      finProdFinEquiv (σ0.symm c, (finRotate p).symm r) := by
  simp [liftPerm]

lemma liftPerm_pow_apply_pair {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (t : ℕ)
    (c : Fin L) (r : Fin p) :
    (liftPerm σ0 ^ t) (finProdFinEquiv (c, r)) =
      finProdFinEquiv ((σ0 ^ t) c, (finRotate p ^ t) r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, liftPerm_apply_pair,
      pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

lemma liftPerm_ne_self {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (j : Fin (L * p)) :
    liftPerm σ0 j ≠ j := by
  rcases finProdFinEquiv.surjective j with ⟨⟨c, r⟩, rfl⟩
  rw [liftPerm_apply_pair]
  intro h
  have h2 := congrArg Prod.snd (finProdFinEquiv.injective h)
  exact finRotate_pow_ne_self hp (t := 1) (by omega) (by omega) r (by simpa using h2)

lemma liftPerm_orbit_card_ge_three {L p : ℕ} (hp : 5 ≤ p) (σ0 : Equiv.Perm (Fin L))
    (j : Fin (L * p)) : 3 ≤ (permOrbit (liftPerm σ0) j).card := by
  rcases finProdFinEquiv.surjective j with ⟨⟨c, r⟩, rfl⟩
  let j0 := finProdFinEquiv (c, r)
  let j1 := (liftPerm σ0 ^ 1) j0
  let j2 := (liftPerm σ0 ^ 2) j0
  have h01 : j0 ≠ j1 := by
    intro h
    simp only [j0, j1, liftPerm_pow_apply_pair, pow_one, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact finRotate_pow_ne_self (by omega) (t := 1) (by omega) (by omega) r (by simpa using h.2.symm)
  have h02 : j0 ≠ j2 := by
    intro h
    simp only [j0, j2, liftPerm_pow_apply_pair, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact finRotate_pow_ne_self (by omega) (t := 2) (by omega) (by omega) r h.2.symm
  have h12 : j1 ≠ j2 := by
    have hj2 : j2 = liftPerm σ0 j1 := by simp [j1, j2, pow_succ', Equiv.Perm.mul_apply]
    rw [hj2]
    exact (liftPerm_ne_self (by omega) σ0 j1).symm
  have hsub : ({j0, j1, j2} : Finset (Fin (L * p))) ⊆ permOrbit (liftPerm σ0) j0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hcard3 : ({j0, j1, j2} : Finset (Fin (L * p))).card = 3 := by
    rw [Finset.card_insert_of_not_mem (by simp [h01, h02]),
      Finset.card_insert_of_not_mem (by simp [h12]), Finset.card_singleton]
  calc 3 = ({j0, j1, j2} : Finset (Fin (L * p))).card := hcard3.symm
    _ ≤ (permOrbit (liftPerm σ0) j0).card := Finset.card_le_card hsub

lemma sliceTout_nonempty {L p : ℕ} (hL : 0 < L) (rShift : Fin p) :
    (sliceTout L p rShift).Nonempty :=
  ⟨finProdFinEquiv (⟨0, hL⟩, rShift),
    Finset.mem_image.mpr ⟨⟨0, hL⟩, Finset.mem_univ _, rfl⟩⟩

lemma sliceTin_eq_image_liftPerm {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) :
    sliceTin L p rShift = (sliceTout L p rShift).image (liftPerm σ0) := by
  ext x
  simp only [sliceTin, sliceTout, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨finProdFinEquiv (σ0.symm c, rShift), ⟨σ0.symm c, rfl⟩, by
      rw [liftPerm_apply_pair, Equiv.apply_symm_apply]⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨σ0 c, (liftPerm_apply_pair σ0 c rShift).symm⟩

lemma sliceTout_disjoint_sliceTin {L p : ℕ} (hp : 2 ≤ p) (rShift : Fin p) :
    Disjoint (sliceTout L p rShift) (sliceTin L p rShift) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨c1, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨c2, _, h2⟩
  have hr := congrArg Prod.snd (finProdFinEquiv.injective h2)
  exact finRotate_pow_ne_self hp (t := 1) (by omega) (by omega) rShift (by simpa using hr)

lemma sliceTout_card (L p : ℕ) (rShift : Fin p) : (sliceTout L p rShift).card = L := by
  rw [sliceTout, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact congrArg Prod.fst (finProdFinEquiv.injective hab)

lemma sliceTin_card (L p : ℕ) (rShift : Fin p) : (sliceTin L p rShift).card = L := by
  rw [sliceTin, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact congrArg Prod.fst (finProdFinEquiv.injective hab)

lemma sliceUnion_card {L p : ℕ} (hp : 2 ≤ p) (rShift : Fin p) :
    (sliceTout L p rShift ∪ sliceTin L p rShift).card = 2 * L := by
  rw [Finset.card_union_of_disjoint (sliceTout_disjoint_sliceTin hp rShift),
    sliceTout_card, sliceTin_card, two_mul]

lemma sliceSpacing {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p)
    {u : Fin (L * p)} (hu : u ∈ sliceTout L p rShift) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ p - 1) :
    (liftPerm σ0 ^ t) u ∉ sliceTout L p rShift := by
  rcases Finset.mem_image.mp hu with ⟨c, _, rfl⟩
  rw [liftPerm_pow_apply_pair]
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨c', _, heq⟩
  have hr := congrArg Prod.snd (finProdFinEquiv.injective heq)
  exact finRotate_pow_ne_self hp ht1 ht2 rShift hr.symm

/-- Projection of `u ∈ Tout ∪ Tin` to its `Fin L` head coordinate for `balEdge`. -/
def headL {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) (u : Fin (L * p)) : Fin L :=
  let c := (finProdFinEquiv.symm u).1
  if u ∈ sliceTin L p rShift then σ0.symm c else c

/-- Projection of `v ∈ Tout ∪ Tin` to its `Fin L` tail coordinate for `balEdge`. -/
def tailL {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) (v : Fin (L * p)) : Fin L :=
  let c := (finProdFinEquiv.symm v).1
  if v ∈ sliceTin L p rShift then c else σ0 c

lemma headL_tout {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) (c : Fin L) :
    headL σ0 rShift (finProdFinEquiv (c, rShift)) = c := by
  have hnot : finProdFinEquiv (c, rShift) ∉ sliceTin L p rShift :=
    Finset.disjoint_left.mp (sliceTout_disjoint_sliceTin hp rShift)
      (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  simp [headL, hnot]

lemma headL_tin {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) (c : Fin L) :
    headL σ0 rShift (finProdFinEquiv (c, finRotate p rShift)) = σ0.symm c := by
  have hmem : finProdFinEquiv (c, finRotate p rShift) ∈ sliceTin L p rShift :=
    Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  simp [headL, hmem]

lemma tailL_tout {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) (c : Fin L) :
    tailL σ0 rShift (finProdFinEquiv (c, rShift)) = σ0 c := by
  have hnot : finProdFinEquiv (c, rShift) ∉ sliceTin L p rShift :=
    Finset.disjoint_left.mp (sliceTout_disjoint_sliceTin hp rShift)
      (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  simp [tailL, hnot]

lemma tailL_tin {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p) (c : Fin L) :
    tailL σ0 rShift (finProdFinEquiv (c, finRotate p rShift)) = c := by
  have hmem : finProdFinEquiv (c, finRotate p rShift) ∈ sliceTin L p rShift :=
    Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  simp [tailL, hmem]

lemma balEdge_eq_pair {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p)
    {u v : Fin (L * p)}
    (hu : u ∈ sliceTout L p rShift ∪ sliceTin L p rShift)
    (hv : v ∈ sliceTout L p rShift ∪ sliceTin L p rShift) :
    balEdge (liftPerm σ0) (sliceTin L p rShift) u v =
      (finProdFinEquiv (headL σ0 rShift u, rShift),
       finProdFinEquiv (tailL σ0 rShift v, finRotate p rShift)) := by
  have h1 : (if u ∈ sliceTin L p rShift then (liftPerm σ0).symm u else u) =
      finProdFinEquiv (headL σ0 rShift u, rShift) := by
    rcases Finset.mem_union.mp hu with hu' | hu'
    · rcases Finset.mem_image.mp hu' with ⟨c, _, rfl⟩
      have hnot : finProdFinEquiv (c, rShift) ∉ sliceTin L p rShift :=
        Finset.disjoint_left.mp (sliceTout_disjoint_sliceTin hp rShift) hu'
      rw [if_neg hnot, headL_tout hp]
    · rcases Finset.mem_image.mp hu' with ⟨c, _, rfl⟩
      rw [if_pos hu', headL_tin, liftPerm_symm_apply_pair, Equiv.symm_apply_apply]
  have h2 : (if v ∈ sliceTin L p rShift then v else liftPerm σ0 v) =
      finProdFinEquiv (tailL σ0 rShift v, finRotate p rShift) := by
    rcases Finset.mem_union.mp hv with hv' | hv'
    · rcases Finset.mem_image.mp hv' with ⟨c, _, rfl⟩
      have hnot : finProdFinEquiv (c, rShift) ∉ sliceTin L p rShift :=
        Finset.disjoint_left.mp (sliceTout_disjoint_sliceTin hp rShift) hv'
      rw [if_neg hnot, tailL_tout hp, liftPerm_apply_pair]
    · rcases Finset.mem_image.mp hv' with ⟨c, _, rfl⟩
      rw [if_pos hv', tailL_tin]
  exact Prod.ext h1 h2

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm
