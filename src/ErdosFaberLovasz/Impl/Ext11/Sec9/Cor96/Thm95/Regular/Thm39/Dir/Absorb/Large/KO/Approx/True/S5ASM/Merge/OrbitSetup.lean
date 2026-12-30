import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.OneFactorCycles

/-!
# Orbit enumeration, chosen black pairs, and winding paths for Section 5.11

Given a `ReadySlice` and an orbit `permOrbit s.σ c₀`, constructs the cyclic
cluster enumeration `orbVc`, the round-robin chosen black pairs `orbJ`, and
verifies all hypotheses of `Lemma45GeneralFixedStatement` for any 1-factor `F`
whose edges incident to the orbit lie in `s.G`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

section OrbitProps

variable {V : Type} [Fintype V] [DecidableEq V]

lemma permOrbit_symm {k : ℕ} (σ : Equiv.Perm (Fin k)) {a b : Fin k}
    (h : b ∈ permOrbit σ a) : a ∈ permOrbit σ b := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with ⟨t, rfl⟩
  have hord : 0 < orderOf σ := orderOf_pos σ
  let q := t / orderOf σ + 1
  have hle : t ≤ q * orderOf σ := by simpa [q, mul_comm] using le_of_lt (Nat.lt_mul_div_succ t hord)
  refine ⟨q * orderOf σ - t, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle,
    pow_mul', pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

lemma permOrbit_trans {k : ℕ} (σ : Equiv.Perm (Fin k)) {a b c : Fin k}
    (h1 : b ∈ permOrbit σ a) (h2 : c ∈ permOrbit σ b) : c ∈ permOrbit σ a := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨t2 + t1, by rw [pow_add, Equiv.Perm.mul_apply]⟩

lemma permOrbit_eq_of_mem {k : ℕ} (σ : Equiv.Perm (Fin k)) {a b : Fin k}
    (h : b ∈ permOrbit σ a) : permOrbit σ b = permOrbit σ a := by
  ext x
  exact ⟨fun hx => permOrbit_trans σ h hx, fun hx => permOrbit_trans σ (permOrbit_symm σ h) hx⟩

lemma permOrbit_mem_pow {k : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k) (t : ℕ) :
    (σ ^ t) a ∈ permOrbit σ a := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨t, rfl⟩

lemma pow_symm_cancel {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : ℕ) (x : Fin k) :
    (σ ^ t) ((σ.symm ^ t) x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply, ih]

lemma symm_pow_cancel {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : ℕ) (x : Fin k) :
    (σ.symm ^ t) ((σ ^ t) x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.symm_apply_apply, ih]

lemma permOrbit_mem_symm_pow {k : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k) (t : ℕ) :
    (σ.symm ^ t) a ∈ permOrbit σ a := by
  have h : a ∈ permOrbit σ ((σ.symm ^ t) a) := by
    classical
    simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨t, pow_symm_cancel σ t a⟩
  exact permOrbit_symm σ h

/-- Cyclic enumeration of `permOrbit σ c₀`. -/
noncomputable def orbFun {k : ℕ} (σ : Equiv.Perm (Fin k)) (c₀ : Fin k)
    (r : Fin (permOrbit σ c₀).card) : Fin k :=
  (σ ^ r.1) c₀

lemma orbFun_mem {k : ℕ} (σ : Equiv.Perm (Fin k)) (c₀ : Fin k)
    (r : Fin (permOrbit σ c₀).card) :
    orbFun σ c₀ r ∈ permOrbit σ c₀ :=
  permOrbit_mem_pow σ c₀ r.1

lemma orbFun_bijective {k : ℕ} (σ : Equiv.Perm (Fin k)) (c₀ : Fin k) :
    Function.Injective (orbFun σ c₀) ∧
    (∀ i ∈ permOrbit σ c₀, ∃ r : Fin (permOrbit σ c₀).card, orbFun σ c₀ r = i) ∧
    (σ ^ (permOrbit σ c₀).card) c₀ = c₀ := by
  classical
  -- Least positive period `d` of `c₀` under `σ`.
  have hex : ∃ d : ℕ, 0 < d ∧ (σ ^ d) c₀ = c₀ :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
  let d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_eq : (σ ^ d) c₀ = c₀ := (Nat.find_spec hex).2
  have hlt_ne : ∀ a b : Fin d, a.1 < b.1 → (σ ^ a.1) c₀ ≠ (σ ^ b.1) c₀ := by
    intro a b hlt hab
    have h1 : (σ ^ a.1) ((σ ^ (b.1 - a.1)) c₀) = (σ ^ a.1) c₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hab.symm
    have h2 : (σ ^ (b.1 - a.1)) c₀ = c₀ := (σ ^ a.1).injective h1
    exact Nat.find_min hex (by omega : b.1 - a.1 < d) ⟨by omega, h2⟩
  have hinj_d : Function.Injective (fun r : Fin d => (σ ^ r.1) c₀) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt_ne a b h hab
    · exact hlt_ne b a h hab.symm
  have himg : Finset.univ.image (fun r : Fin d => (σ ^ r.1) c₀) = permOrbit σ c₀ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; exact permOrbit_mem_pow σ c₀ r.1
    · intro hx
      simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨t, rfl⟩
      refine ⟨⟨t % d, Nat.mod_lt t hd_pos⟩, ?_⟩
      have hdiv : t = t % d + d * (t / d) := by rw [add_comm]; exact (Nat.div_add_mod t d).symm
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul]
      have hpow : ∀ m : ℕ, ((σ ^ d) ^ m) c₀ = c₀ := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd_eq]
      rw [hpow]
  have hd_eq_L : d = (permOrbit σ c₀).card := by
    have := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hinj_d, Finset.card_fin] at this
    exact this
  refine ⟨?_, ?_, by rw [← hd_eq_L]; exact hd_eq⟩
  · intro a b hab
    have hfin := @hinj_d ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) hfin)
  · intro i hi
    rw [← himg, Finset.mem_image] at hi
    rcases hi with ⟨r, _, rfl⟩
    exact ⟨⟨r.1, by omega⟩, rfl⟩

lemma orbFun_cycSucc {k : ℕ} (σ : Equiv.Perm (Fin k)) (c₀ : Fin k)
    (hL : 0 < (permOrbit σ c₀).card) (r : Fin (permOrbit σ c₀).card) :
    orbFun σ c₀ (cycSucc hL r) = σ (orbFun σ c₀ r) := by
  dsimp only [orbFun, cycSucc]
  have hwrap := (orbFun_bijective σ c₀).2.2
  by_cases hlt : r.1 + 1 < (permOrbit σ c₀).card
  · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
  · have hEq : r.1 + 1 = (permOrbit σ c₀).card := by omega
    rw [hEq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
      ← pow_succ', hEq, hwrap]

/-- A cluster `i` is neutral if it is neither out-red nor in-red. -/
def isNeutral {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (i : Fin s.k) : Prop :=
  i ∉ redOutClusters s.cl s.R ∧ i ∉ redInClusters s.cl s.R

/-- Round-robin chosen black cluster pairs for residue `r_rem < p - 4`:
`i` is `(r_rem + 1)` steps after an in-red cluster. -/
def isChosenBlack {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (r_rem : ℕ) (i : Fin s.k) : Prop :=
  ((s.σ.symm ^ (r_rem + 1)) i) ∈ redInClusters s.cl s.R

lemma isChosenBlack_neutral {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) {r_rem : ℕ} (hr : r_rem < p - 4) {i : Fin s.k}
    (hi : isChosenBlack s r_rem i) :
    isNeutral s i ∧ isNeutral s (s.σ i) := by
  have hb := (s.hRed5in _ hi).2
  have h1 := hb (r_rem + 1) (by omega) (by omega)
  have h2 := hb (r_rem + 2) (by omega) (by omega)
  rw [pow_symm_cancel] at h1
  have h2eq : (s.σ ^ (r_rem + 2)) ((s.σ.symm ^ (r_rem + 1)) i) = s.σ i := by
    rw [show r_rem + 2 = (r_rem + 1) + 1 from rfl, pow_succ', Equiv.Perm.mul_apply,
      pow_symm_cancel]
  rw [h2eq] at h2
  simp only [Finset.mem_union, not_or] at h1 h2
  exact ⟨h1, h2⟩

lemma isChosenBlack_disjoint {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < p - 4) (hr₂ : r₂ < p - 4) (hne : r₁ ≠ r₂) {i : Fin s.k}
    (h1 : isChosenBlack s r₁ i) (h2 : isChosenBlack s r₂ i) : False := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this hr₂ hr₁ hne.symm h2 h1 (by omega)
  let b₁ := (s.σ.symm ^ (r₁ + 1)) i
  let b₂ := (s.σ.symm ^ (r₂ + 1)) i
  have hrel : (s.σ ^ (r₂ - r₁)) b₂ = b₁ := by
    dsimp only [b₁, b₂]
    have hsplit : r₂ + 1 = (r₂ - r₁) + (r₁ + 1) := by omega
    rw [hsplit, pow_add, Equiv.Perm.mul_apply, pow_symm_cancel]
  have hnot := (s.hRed5in b₂ h2).2 (r₂ - r₁) (by omega) (by omega)
  rw [hrel, Finset.mem_union, not_or] at hnot
  exact hnot.2 h1

lemma exists_redIn_in_orbit {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (c₀ : Fin s.k) :
    ∃ b ∈ permOrbit s.σ c₀, b ∈ redInClusters s.cl s.R := by
  rcases s.hRed0 with ⟨ℓ, hℓ, c, x, _, hxexc, hcov, hdeg⟩
  obtain ⟨j, hj⟩ := hcov c₀
  have hin : 0 < inFrom s.G (x j) ((permOrbit s.σ (c j)).biUnion s.cl) := by
    rw [(hdeg j).2]; exact hκ
  rw [inFrom, Finset.card_pos] at hin
  obtain ⟨a, ha⟩ := hin
  rw [Finset.mem_filter] at ha
  rcases ha with ⟨haG, ha2, ha1⟩
  rw [Finset.mem_biUnion] at ha1
  rcases ha1 with ⟨i₁, hi₁orb, hai₁⟩
  have haR : a ∈ s.R := by
    by_contra haNR
    obtain ⟨i', _, hi'2⟩ := s.hNonred a haG haNR
    have hx := (s.hcover (x j)).mp (hxexc j) (s.σ i')
    rw [← ha2] at hx
    exact hx hi'2
  have hi₁out : i₁ ∈ redOutClusters s.cl s.R :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haR, hai₁⟩
  have hσi₁in : s.σ i₁ ∈ redInClusters s.cl s.R := (s.hRed5out i₁ hi₁out).1
  refine ⟨s.σ i₁, ?_, hσi₁in⟩
  rw [permOrbit_eq_of_mem s.σ hj]
  exact permOrbit_trans s.σ hi₁orb (permOrbit_mem_pow s.σ i₁ 1)

/-- The cyclic cluster family `Vc : Fin L → Finset V` of `permOrbit s.σ c₀`. -/
noncomputable def orbVc {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (c₀ : Fin s.k)
    (r : Fin (permOrbit s.σ c₀).card) : Finset V :=
  s.cl (orbFun s.σ c₀ r)

/-- The chosen black pair indices `J ⊆ Fin L` on `permOrbit s.σ c₀`. -/
noncomputable def orbJ {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (c₀ : Fin s.k) (r_rem : ℕ) :
    Finset (Fin (permOrbit s.σ c₀).card) := by
  classical
  exact Finset.univ.filter (fun r => isChosenBlack s r_rem (orbFun s.σ c₀ r))

lemma orbJ_nonempty {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (c₀ : Fin s.k) (r_rem : ℕ) :
    (orbJ s c₀ r_rem).Nonempty := by
  classical
  obtain ⟨b, hborb, hbin⟩ := exists_redIn_in_orbit s hκ c₀
  have hmem : (s.σ ^ (r_rem + 1)) b ∈ permOrbit s.σ c₀ :=
    permOrbit_trans s.σ hborb (permOrbit_mem_pow s.σ b (r_rem + 1))
  obtain ⟨r, hr⟩ := (orbFun_bijective s.σ c₀).2.1 _ hmem
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  dsimp only [isChosenBlack]
  rw [hr, symm_pow_cancel]
  exact hbin

lemma nonred_out_step {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (c₀ : Fin s.k)
    {F : Finset (V × V)} (hF : IsOneFactor F)
    (hFG : ∀ a ∈ F, (a.1 ∈ (permOrbit s.σ c₀).biUnion s.cl ∨
      a.2 ∈ (permOrbit s.σ c₀).biUnion s.cl) → a ∈ s.G)
    {r : Fin (permOrbit s.σ c₀).card} (hnot : orbFun s.σ c₀ r ∉ redOutClusters s.cl s.R)
    {v : V} (hv : v ∈ orbVc s c₀ r) :
    ofPerm hF v ∈ orbVc s c₀ (cycSucc (by have := s.hcyc c₀; omega) r) := by
  have hL : 0 < (permOrbit s.σ c₀).card := by have := s.hcyc c₀; omega
  have hmemF : (v, ofPerm hF v) ∈ F := (mem_of_ofPerm_eq hF).mpr rfl
  have hvU : v ∈ (permOrbit s.σ c₀).biUnion s.cl :=
    Finset.mem_biUnion.mpr ⟨orbFun s.σ c₀ r, orbFun_mem s.σ c₀ r, hv⟩
  have hmemG : (v, ofPerm hF v) ∈ s.G := hFG _ hmemF (Or.inl hvU)
  have hnotR : (v, ofPerm hF v) ∉ s.R := fun hR =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (v, ofPerm hF v), hR, hv⟩)
  obtain ⟨i, hi1, hi2⟩ := s.hNonred _ hmemG hnotR
  have hieq : i = orbFun s.σ c₀ r := by
    by_contra hne
    exact Finset.disjoint_left.mp (s.hdisj i _ hne) hi1 hv
  subst hieq
  dsimp only [orbVc]
  rw [orbFun_cycSucc s.σ c₀ hL r]
  exact hi2

lemma nonred_in_step {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (c₀ : Fin s.k)
    {F : Finset (V × V)} (hF : IsOneFactor F)
    (hFG : ∀ a ∈ F, (a.1 ∈ (permOrbit s.σ c₀).biUnion s.cl ∨
      a.2 ∈ (permOrbit s.σ c₀).biUnion s.cl) → a ∈ s.G)
    {r : Fin (permOrbit s.σ c₀).card}
    (hnot : orbFun s.σ c₀ (cycSucc (by have := s.hcyc c₀; omega) r) ∉ redInClusters s.cl s.R)
    {w : V} (hw : w ∈ orbVc s c₀ (cycSucc (by have := s.hcyc c₀; omega) r)) :
    (ofPerm hF).symm w ∈ orbVc s c₀ r := by
  have hL : 0 < (permOrbit s.σ c₀).card := by have := s.hcyc c₀; omega
  have hmemF : ((ofPerm hF).symm w, w) ∈ F := (mem_of_ofPerm_eq hF).mpr (Equiv.apply_symm_apply _ _)
  have hwU : w ∈ (permOrbit s.σ c₀).biUnion s.cl :=
    Finset.mem_biUnion.mpr ⟨orbFun s.σ c₀ (cycSucc hL r), orbFun_mem s.σ c₀ _, hw⟩
  have hmemG : ((ofPerm hF).symm w, w) ∈ s.G := hFG _ hmemF (Or.inr hwU)
  have hnotR : ((ofPerm hF).symm w, w) ∉ s.R := fun hR =>
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ofPerm hF).symm w, w), hR, hw⟩)
  obtain ⟨i, hi1, hi2⟩ := s.hNonred _ hmemG hnotR
  have hσeq : s.σ i = orbFun s.σ c₀ (cycSucc hL r) := by
    by_contra hne
    exact Finset.disjoint_left.mp (s.hdisj (s.σ i) _ hne) hi2 hw
  rw [orbFun_cycSucc s.σ c₀ hL r] at hσeq
  have hieq : i = orbFun s.σ c₀ r := s.σ.injective hσeq
  subst hieq
  exact hi1

lemma orbVc_subset_incidentVerts {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (c₀ : Fin s.k)
    {r_rem : ℕ} (hr : r_rem < p - 4)
    {F : Finset (V × V)} (hF : IsOneFactor F)
    (hFG : ∀ a ∈ F, (a.1 ∈ (permOrbit s.σ c₀).biUnion s.cl ∨
      a.2 ∈ (permOrbit s.σ c₀).biUnion s.cl) → a ∈ s.G)
    (r : Fin (permOrbit s.σ c₀).card) :
    orbVc s c₀ r ⊆ incidentVerts (cycleSub F ((orbJ s c₀ r_rem).biUnion (orbVc s c₀))) := by
  classical
  have hL : 0 < (permOrbit s.σ c₀).card := by have := s.hcyc c₀; omega
  intro v hv
  rw [mem_incidentVerts_cycleSub hF]
  -- Find the least `d` such that `(s.σ.symm ^ d) (orbFun s.σ c₀ r) ∈ redInClusters`.
  have hex : ∃ d : ℕ, (s.σ.symm ^ d) (orbFun s.σ c₀ r) ∈ redInClusters s.cl s.R := by
    obtain ⟨b, hborb, hbin⟩ := exists_redIn_in_orbit s hκ c₀
    have hmem : orbFun s.σ c₀ r ∈ permOrbit s.σ b := by
      rw [permOrbit_eq_of_mem s.σ hborb]; exact orbFun_mem s.σ c₀ r
    simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [← hd, symm_pow_cancel]
    exact hbin
  let d := Nat.find hex
  have hd_in : (s.σ.symm ^ d) (orbFun s.σ c₀ r) ∈ redInClusters s.cl s.R := Nat.find_spec hex
  -- Walk backward `d` steps from `v ∈ orbVc r` to `u ∈ cl b`.
  have hback : ∀ t : ℕ, t ≤ d →
      ∃ u : V, u ∈ s.cl ((s.σ.symm ^ t) (orbFun s.σ c₀ r)) ∧ ofReach F u v := by
    intro t
    induction t with
    | zero =>
      intro _; exact ⟨v, hv, ofReach_refl F v⟩
    | succ t ih =>
      intro ht
      obtain ⟨u, hu, huv⟩ := ih (by omega)
      have hnot_in : (s.σ.symm ^ t) (orbFun s.σ c₀ r) ∉ redInClusters s.cl s.R :=
        Nat.find_min hex (by omega)
      have horb_prev : (s.σ.symm ^ (t + 1)) (orbFun s.σ c₀ r) ∈ permOrbit s.σ c₀ :=
        permOrbit_trans s.σ (orbFun_mem s.σ c₀ r) (permOrbit_mem_symm_pow s.σ _ (t + 1))
      obtain ⟨r_prev, hr_prev⟩ := (orbFun_bijective s.σ c₀).2.1 _ horb_prev
      have hsucc : orbFun s.σ c₀ (cycSucc hL r_prev) = (s.σ.symm ^ t) (orbFun s.σ c₀ r) := by
        rw [orbFun_cycSucc s.σ c₀ hL r_prev, hr_prev, pow_succ', Equiv.Perm.mul_apply,
          Equiv.apply_symm_apply]
      have hu' : u ∈ orbVc s c₀ (cycSucc hL r_prev) := by dsimp only [orbVc]; rwa [hsucc]
      have hnot' : orbFun s.σ c₀ (cycSucc hL r_prev) ∉ redInClusters s.cl s.R := by
        rwa [hsucc]
      have hprev_mem := nonred_in_step s c₀ hF hFG hnot' hu'
      refine ⟨(ofPerm hF).symm u, ?_, ofReach_trans (ofReach_step ?_) huv⟩
      · dsimp only [orbVc] at hprev_mem; rwa [hr_prev] at hprev_mem
      · exact (mem_of_ofPerm_eq hF).mpr (Equiv.apply_symm_apply _ _)
  obtain ⟨u, hu, huv⟩ := hback d le_rfl
  let b := (s.σ.symm ^ d) (orbFun s.σ c₀ r)
  have hborb : b ∈ permOrbit s.σ c₀ :=
    permOrbit_trans s.σ (orbFun_mem s.σ c₀ r) (permOrbit_mem_symm_pow s.σ _ d)
  -- Walk forward `r_rem + 1` steps from `u ∈ cl b` to `w ∈ cl ((s.σ ^ (r_rem + 1)) b)`.
  have hfwd : ∀ t : ℕ, t ≤ r_rem + 1 →
      ∃ w : V, w ∈ s.cl ((s.σ ^ t) b) ∧ ofReach F u w := by
    intro t
    induction t with
    | zero => intro _; exact ⟨u, hu, ofReach_refl F u⟩
    | succ t ih =>
      intro ht
      obtain ⟨w, hw, huw⟩ := ih (by omega)
      have hnot_out : (s.σ ^ t) b ∉ redOutClusters s.cl s.R := by
        by_cases ht0 : t = 0
        · rw [ht0, pow_zero, Equiv.Perm.one_apply]
          exact Finset.disjoint_right.mp s.hRed6 hd_in
        · have h5 := (s.hRed5in b hd_in).2 t (by omega) (by omega)
          rw [Finset.mem_union, not_or] at h5
          exact h5.1
      have horb_cur : (s.σ ^ t) b ∈ permOrbit s.σ c₀ :=
        permOrbit_trans s.σ hborb (permOrbit_mem_pow s.σ b t)
      obtain ⟨r_cur, hr_cur⟩ := (orbFun_bijective s.σ c₀).2.1 _ horb_cur
      have hw' : w ∈ orbVc s c₀ r_cur := by dsimp only [orbVc]; rwa [hr_cur]
      have hnot' : orbFun s.σ c₀ r_cur ∉ redOutClusters s.cl s.R := by rwa [hr_cur]
      have hnext := nonred_out_step s c₀ hF hFG hnot' hw'
      refine ⟨ofPerm hF w, ?_, ofReach_trans huw (ofReach_step ((mem_of_ofPerm_eq hF).mpr rfl))⟩
      dsimp only [orbVc] at hnext
      rw [orbFun_cycSucc s.σ c₀ hL r_cur, hr_cur, ← Equiv.Perm.mul_apply, ← pow_succ'] at hnext
      exact hnext
  obtain ⟨w, hw, huw⟩ := hfwd (r_rem + 1) le_rfl
  have hworb : (s.σ ^ (r_rem + 1)) b ∈ permOrbit s.σ c₀ :=
    permOrbit_trans s.σ hborb (permOrbit_mem_pow s.σ b (r_rem + 1))
  obtain ⟨r_end, hr_end⟩ := (orbFun_bijective s.σ c₀).2.1 _ hworb
  refine ⟨w, Finset.mem_biUnion.mpr ⟨r_end, ?_, ?_⟩, ofReach_trans (ofReach_symm hF huv) huw⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [isChosenBlack]
    rw [hr_end, symm_pow_cancel]
    exact hd_in
  · dsimp only [orbVc]; rwa [hr_end]

lemma isPerfectMatchingBetween_orbJ {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (c₀ : Fin s.k)
    {r_rem : ℕ} (hr : r_rem < p - 4)
    {F : Finset (V × V)} (hF : IsOneFactor F)
    (hFG : ∀ a ∈ F, (a.1 ∈ (permOrbit s.σ c₀).biUnion s.cl ∨
      a.2 ∈ (permOrbit s.σ c₀).biUnion s.cl) → a ∈ s.G)
    {r : Fin (permOrbit s.σ c₀).card} (hrJ : r ∈ orbJ s c₀ r_rem) :
    IsPerfectMatchingBetween (cycleSub F ((orbJ s c₀ r_rem).biUnion (orbVc s c₀)))
      (orbVc s c₀ r) (orbVc s c₀ (cycSucc (by have := s.hcyc c₀; omega) r)) := by
  classical
  have hL : 0 < (permOrbit s.σ c₀).card := by have := s.hcyc c₀; omega
  have hch : isChosenBlack s r_rem (orbFun s.σ c₀ r) := (Finset.mem_filter.mp hrJ).2
  have hneu := isChosenBlack_neutral s hr hch
  set S := (orbJ s c₀ r_rem).biUnion (orbVc s c₀)
  constructor
  · intro a ha
    have haS : a ∈ S := Finset.mem_biUnion.mpr ⟨r, hrJ, ha⟩
    have hnext : ofPerm hF a ∈ orbVc s c₀ (cycSucc hL r) :=
      nonred_out_step s c₀ hF hFG hneu.1.1 ha
    refine ⟨ofPerm hF a, ⟨hnext, mem_cycleSub_iff.mpr
      ⟨(mem_of_ofPerm_eq hF).mpr rfl, a, haS, ofReach_refl F a⟩⟩, ?_⟩
    rintro b ⟨_, hb⟩
    exact ((mem_of_ofPerm_eq hF).mp (cycleSub_subset F S hb)).symm
  · intro b hb
    have hnotIn : orbFun s.σ c₀ (cycSucc hL r) ∉ redInClusters s.cl s.R := by
      rw [orbFun_cycSucc s.σ c₀ hL r]; exact hneu.2.2
    have hprev : (ofPerm hF).symm b ∈ orbVc s c₀ r :=
      nonred_in_step s c₀ hF hFG hnotIn hb
    have hprevS : (ofPerm hF).symm b ∈ S := Finset.mem_biUnion.mpr ⟨r, hrJ, hprev⟩
    refine ⟨(ofPerm hF).symm b, ⟨hprev, mem_cycleSub_iff.mpr
      ⟨(mem_of_ofPerm_eq hF).mpr (Equiv.apply_symm_apply _ _),
       (ofPerm hF).symm b, hprevS, ofReach_refl F _⟩⟩, ?_⟩
    rintro a ⟨_, ha⟩
    have h1 := (mem_of_ofPerm_eq hF).mp (cycleSub_subset F S ha)
    exact (Equiv.eq_symm_apply _).mpr h1

end OrbitProps

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge
