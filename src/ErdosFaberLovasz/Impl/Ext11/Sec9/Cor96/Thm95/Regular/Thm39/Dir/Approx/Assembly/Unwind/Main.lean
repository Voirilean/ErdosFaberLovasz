import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-!
# Lemma 4.4 of Osthus–Staden: unwinding blown-up cycles

Proves `ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement`:
for a prime `p > 2` and `n ≥ 3`, the `p`-fold blow-up of the directed `n`-cycle
admits a `(p - 1)`-unwinding into pairwise edge-disjoint directed Hamilton
cycles `C 0, ..., C (p - 2)` such that:
- if `Nat.Coprime p n`, then for each `d` and `i : Fin p`, the vertices
  `(j, i)` (`0 ≤ j < n`) have pairwise cyclic distance at least `p` on `C d`;
- if `¬ Nat.Coprime p n`, then for each `d` and `i : Fin p`, the vertices
  `(j, i)` (`0 ≤ j < n - 2`) have pairwise cyclic distance at least `p` on `C d`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Unwind.Main

open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

section Helpers

private lemma cycDistFin_of_lt {N : ℕ} {a b : Fin N} (hab : a.1 < b.1) :
    cycDistFin N a b = b.1 - a.1 := by
  unfold cycDistFin
  have h1 : b.1 + N - a.1 = (b.1 - a.1) + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycDistFin_of_gt {N : ℕ} {a b : Fin N} (hba : b.1 < a.1) :
    cycDistFin N a b = N - (a.1 - b.1) := by
  unfold cycDistFin
  have h1 : b.1 + N - a.1 = N - (a.1 - b.1) := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_natCast_eq_iff_modEq {p a b : ℕ} :
    ((a : ZMod p) = (b : ZMod p)) ↔ a % p = b % p :=
  ZMod.natCast_eq_natCast_iff' a b p

private lemma step_ne_zero_zmod {p : ℕ} (hp : Nat.Prime p) (d : Fin (p - 1)) :
    ((d.1 : ZMod p) + 1) ≠ 0 := by
  have hcast : ((d.1 : ZMod p) + 1) = ((d.1 + 1 : ℕ) : ZMod p) := by push_cast; rfl
  rw [hcast, Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have hle : p ≤ d.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have hd := d.2
  have hp2 := hp.two_le
  omega

private lemma coprime_sub_two {p n : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnc : ¬ Nat.Coprime p n) :
    Nat.Coprime p (n - 2) := by
  have hpn : p ∣ n := by
    by_contra hndvd
    exact hnc (hp.coprime_iff_not_dvd.mpr hndvd)
  rw [hp.coprime_iff_not_dvd]
  intro hpdvd
  have hsub : p ∣ n - (n - 2) := Nat.dvd_sub' hpn hpdvd
  have h2 : n - (n - 2) = 2 := by omega
  rw [h2] at hsub
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hsub
  omega

private lemma nat_ge_of_dvd_of_pos {p m : ℕ} (hpos : 0 < m) (hdvd : p ∣ m) : p ≤ m :=
  Nat.le_of_dvd hpos hdvd

private lemma dvd_sub_of_mod_eq {p a b : ℕ} (hab : b ≤ a) (hmod : a % p = b % p) :
    p ∣ a - b := by
  refine ⟨a / p - b / p, ?_⟩
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  have hle : b / p ≤ a / p := Nat.div_le_div_right hab
  have hmul : p * (a / p - b / p) + p * (b / p) = p * (a / p) := by
    rw [← mul_add, Nat.sub_add_cancel hle]
  omega

private lemma mod_add_eq_add_mod {m a b : ℕ} : (a % m + b) % m = (a + b) % m := by
  rw [Nat.add_mod (a % m), Nat.mod_mod, ← Nat.add_mod]

end Helpers

section CoprimeCase

private def coprimeFun {p n : ℕ} (hp0 : 0 < p) (hn0 : 0 < n) (d : Fin (p - 1)) :
    Fin (n * p) → Fin n × Fin p :=
  fun t =>
    (⟨t.1 % n, Nat.mod_lt _ hn0⟩, ⟨(t.1 * (d.1 + 1)) % p, Nat.mod_lt _ hp0⟩)

private lemma coprimeFun_injective {p n : ℕ} (hp : Nat.Prime p) (hn0 : 0 < n)
    (hcop : Nat.Coprime p n) (d : Fin (p - 1)) :
    Function.Injective (coprimeFun hp.pos hn0 d) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro t₁ t₂ h
  have h1 : t₁.1 % n = t₂.1 % n := congrArg (fun x => x.1.1) h
  have h2 : (t₁.1 * (d.1 + 1)) % p = (t₂.1 * (d.1 + 1)) % p := congrArg (fun x => x.2.1) h
  have h2z : ((t₁.1 : ZMod p) * ((d.1 : ZMod p) + 1)) =
      ((t₂.1 : ZMod p) * ((d.1 : ZMod p) + 1)) := by
    have := zmod_natCast_eq_iff_modEq.mpr h2
    push_cast at this
    exact this
  have htz : (t₁.1 : ZMod p) = (t₂.1 : ZMod p) :=
    mul_right_cancel₀ (step_ne_zero_zmod hp d) h2z
  have htp : t₁.1 % p = t₂.1 % p := zmod_natCast_eq_iff_modEq.mp htz
  rcases le_total t₁.1 t₂.1 with hle | hle
  · have hdn : n ∣ t₂.1 - t₁.1 := dvd_sub_of_mod_eq hle h1.symm
    have hdp : p ∣ t₂.1 - t₁.1 := dvd_sub_of_mod_eq hle htp.symm
    have hdnp : p * n ∣ t₂.1 - t₁.1 := hcop.mul_dvd_of_dvd_of_dvd hdp hdn
    have ht₂ : t₂.1 < p * n := Nat.mul_comm n p ▸ t₂.2
    have hlt : t₂.1 - t₁.1 < p * n := by omega
    have hzero : t₂.1 - t₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdnp hlt
    exact Fin.ext (by omega)
  · have hdn : n ∣ t₁.1 - t₂.1 := dvd_sub_of_mod_eq hle h1
    have hdp : p ∣ t₁.1 - t₂.1 := dvd_sub_of_mod_eq hle htp
    have hdnp : p * n ∣ t₁.1 - t₂.1 := hcop.mul_dvd_of_dvd_of_dvd hdp hdn
    have ht₁ : t₁.1 < p * n := Nat.mul_comm n p ▸ t₁.2
    have hlt : t₁.1 - t₂.1 < p * n := by omega
    have hzero : t₁.1 - t₂.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdnp hlt
    exact Fin.ext (by omega)

private noncomputable def coprimeEquiv {p n : ℕ} (hp : Nat.Prime p) (hn0 : 0 < n)
    (hcop : Nat.Coprime p n) (d : Fin (p - 1)) :
    Fin (n * p) ≃ Fin n × Fin p :=
  Equiv.ofBijective (coprimeFun hp.pos hn0 d)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨coprimeFun_injective hp hn0 hcop d, by simp [Fintype.card_prod]⟩)

private lemma coprimeEquiv_edge {p n : ℕ} (hp : Nat.Prime p) (hn0 : 0 < n)
    (hcop : Nat.Coprime p n) (d : Fin (p - 1)) (t : Fin (n * p)) :
    let hnp : 0 < n * p := Nat.mul_pos hn0 hp.pos
    let e := dirCycleEdge hnp (coprimeEquiv hp hn0 hcop d) t
    e.2.1 = cycSucc hn0 e.1.1 ∧
    e.2.2.1 = (e.1.2.1 + (d.1 + 1)) % p := by
  intro hnp e
  have h1 : (coprimeEquiv hp hn0 hcop d t).1.1 = t.1 % n := rfl
  have h2 : (coprimeEquiv hp hn0 hcop d t).2.1 = (t.1 * (d.1 + 1)) % p := rfl
  have hnext1 :
      (coprimeEquiv hp hn0 hcop d ⟨(t.1 + 1) % (n * p), Nat.mod_lt _ hnp⟩).1.1 =
        (t.1 + 1) % n := by
    change ((t.1 + 1) % (n * p)) % n = (t.1 + 1) % n
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right n p)
  have hnext2 :
      (coprimeEquiv hp hn0 hcop d ⟨(t.1 + 1) % (n * p), Nat.mod_lt _ hnp⟩).2.1 =
        ((t.1 + 1) * (d.1 + 1)) % p := by
    change (((t.1 + 1) % (n * p)) * (d.1 + 1)) % p = ((t.1 + 1) * (d.1 + 1)) % p
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left p n), ← Nat.mul_mod]
  constructor
  · ext
    change (coprimeEquiv hp hn0 hcop d ⟨(t.1 + 1) % (n * p), Nat.mod_lt _ hnp⟩).1.1 =
      ((coprimeEquiv hp hn0 hcop d t).1.1 + 1) % n
    rw [hnext1, h1, mod_add_eq_add_mod]
  · change (coprimeEquiv hp hn0 hcop d ⟨(t.1 + 1) % (n * p), Nat.mod_lt _ hnp⟩).2.1 =
      ((coprimeEquiv hp hn0 hcop d t).2.1 + (d.1 + 1)) % p
    rw [hnext2, h2, mod_add_eq_add_mod]
    congr 1
    ring

private lemma coprime_dist_ge {p n : ℕ} (hp : Nat.Prime p) (hn0 : 0 < n)
    (hcop : Nat.Coprime p n) (d : Fin (p - 1))
    (hcard_eq : Fintype.card (Fin n × Fin p) = n * p)
    (i : Fin p) {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    let f := (finCongr hcard_eq).trans (coprimeEquiv hp hn0 hcop d)
    p ≤ cycDistFin (Fintype.card (Fin n × Fin p))
      (f.symm (⟨a, ha⟩, i)) (f.symm (⟨b, hb⟩, i)) := by
  intro f
  set t₁ := f.symm (⟨a, ha⟩, i)
  set t₂ := f.symm (⟨b, hb⟩, i)
  have h1_val : coprimeEquiv hp hn0 hcop d (finCongr hcard_eq t₁) = (⟨a, ha⟩, i) :=
    f.apply_symm_apply (⟨a, ha⟩, i)
  have h2_val : coprimeEquiv hp hn0 hcop d (finCongr hcard_eq t₂) = (⟨b, hb⟩, i) :=
    f.apply_symm_apply (⟨b, hb⟩, i)
  have hne_t : t₁.1 ≠ t₂.1 := by
    intro hEq
    have hteq : t₁ = t₂ := Fin.ext hEq
    have hpair : ((⟨a, ha⟩ : Fin n), i) = (⟨b, hb⟩, i) := by
      rw [← h1_val, ← h2_val, hteq]
    exact hab (congrArg (fun x => x.1.1) hpair)
  have hm1 : (t₁.1 * (d.1 + 1)) % p = i.1 := by
    have := congrArg (fun x => x.2.1) h1_val
    simpa [coprimeEquiv, coprimeFun, finCongr] using this
  have hm2 : (t₂.1 * (d.1 + 1)) % p = i.1 := by
    have := congrArg (fun x => x.2.1) h2_val
    simpa [coprimeEquiv, coprimeFun, finCongr] using this
  haveI : Fact p.Prime := ⟨hp⟩
  have htmod : t₁.1 % p = t₂.1 % p := by
    have hz := zmod_natCast_eq_iff_modEq.mpr (hm1.trans hm2.symm)
    push_cast at hz
    exact zmod_natCast_eq_iff_modEq.mp (mul_right_cancel₀ (step_ne_zero_zmod hp d) hz)
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · rw [cycDistFin_of_lt hlt]
    exact nat_ge_of_dvd_of_pos (by omega) (dvd_sub_of_mod_eq hlt.le htmod.symm)
  · rw [cycDistFin_of_gt hgt]
    have hd1 : p ∣ t₁.1 - t₂.1 := dvd_sub_of_mod_eq hgt.le htmod
    have hd2 : p ∣ Fintype.card (Fin n × Fin p) := by rw [hcard_eq]; exact dvd_mul_left p n
    have hd3 : p ∣ Fintype.card (Fin n × Fin p) - (t₁.1 - t₂.1) := Nat.dvd_sub' hd2 hd1
    have hpos : 0 < Fintype.card (Fin n × Fin p) - (t₁.1 - t₂.1) := by
      have := t₁.2; omega
    exact nat_ge_of_dvd_of_pos hpos hd3

end CoprimeCase

section NonCoprimeCase

private def nonCoprimeFun {p n : ℕ} (hp0 : 0 < p) (hn3 : 3 ≤ n) (d : Fin (p - 1)) :
    Fin (n * p) → Fin n × Fin p :=
  fun t =>
    let q := t.1 / n
    let r := t.1 % n
    let n' := n - 2
    let step := d.1 + 1
    let second : ℕ :=
      if r < n' then
        ((q * n' + r) * step) % p
      else if r = n' then
        (((q + 1) * n') * step) % p
      else
        ((((q + 1) * n') + 1) * step) % p
    (⟨r, Nat.mod_lt _ (by omega)⟩, ⟨second, by
      dsimp [second]
      split_ifs <;> exact Nat.mod_lt _ hp0⟩)

private lemma nonCoprimeFun_injective {p n : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnc : ¬ Nat.Coprime p n) (d : Fin (p - 1)) :
    Function.Injective (nonCoprimeFun hp.pos hn3 d) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcop' : Nat.Coprime p (n - 2) := coprime_sub_two hp hp2 hn3 hnc
  have hn'_ne : ((n - 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact hp.coprime_iff_not_dvd.mp hcop'
  have hstep_ne := step_ne_zero_zmod hp d
  intro t₁ t₂ h
  have hr : t₁.1 % n = t₂.1 % n := congrArg (fun x => x.1.1) h
  have hs : (nonCoprimeFun hp.pos hn3 d t₁).2.1 = (nonCoprimeFun hp.pos hn3 d t₂).2.1 :=
    congrArg (fun x => x.2.1) h
  set q₁ := t₁.1 / n
  set q₂ := t₂.1 / n
  set r := t₁.1 % n
  have hq₁_lt : q₁ < p := Nat.div_lt_of_lt_mul t₁.2
  have hq₂_lt : q₂ < p := Nat.div_lt_of_lt_mul t₂.2
  have hq_eq : q₁ = q₂ := by
    have hqz : (q₁ : ZMod p) = (q₂ : ZMod p) := by
      dsimp [nonCoprimeFun] at hs
      rw [← hr] at hs
      change (if r < n - 2 then ((q₁ * (n - 2) + r) * (d.1 + 1)) % p
        else if r = n - 2 then ((q₁ + 1) * (n - 2) * (d.1 + 1)) % p
        else (((q₁ + 1) * (n - 2) + 1) * (d.1 + 1)) % p) =
        (if r < n - 2 then ((q₂ * (n - 2) + r) * (d.1 + 1)) % p
        else if r = n - 2 then ((q₂ + 1) * (n - 2) * (d.1 + 1)) % p
        else (((q₂ + 1) * (n - 2) + 1) * (d.1 + 1)) % p) at hs
      split_ifs at hs with hlt heq
      · have hz := zmod_natCast_eq_iff_modEq.mpr hs
        push_cast at hz
        have hz1 := mul_right_cancel₀ hstep_ne hz
        have hz2 : (q₁ : ZMod p) * ((n - 2 : ℕ) : ZMod p) =
            (q₂ : ZMod p) * ((n - 2 : ℕ) : ZMod p) := add_right_cancel hz1
        exact mul_right_cancel₀ hn'_ne hz2
      · have hz := zmod_natCast_eq_iff_modEq.mpr hs
        push_cast at hz
        have hz1 := mul_right_cancel₀ hstep_ne hz
        have hz2 := mul_right_cancel₀ hn'_ne hz1
        exact add_right_cancel hz2
      · have hz := zmod_natCast_eq_iff_modEq.mpr hs
        push_cast at hz
        have hz1 := mul_right_cancel₀ hstep_ne hz
        have hz2 : ((q₁ : ZMod p) + 1) * ((n - 2 : ℕ) : ZMod p) =
            ((q₂ : ZMod p) + 1) * ((n - 2 : ℕ) : ZMod p) := add_right_cancel hz1
        have hz3 := mul_right_cancel₀ hn'_ne hz2
        exact add_right_cancel hz3
    have hqmod := zmod_natCast_eq_iff_modEq.mp hqz
    rw [Nat.mod_eq_of_lt hq₁_lt, Nat.mod_eq_of_lt hq₂_lt] at hqmod
    exact hqmod
  apply Fin.ext
  have hdiv₁ : n * q₁ + r = t₁.1 := Nat.div_add_mod t₁.1 n
  have hdiv₂ : n * q₂ + t₂.1 % n = t₂.1 := Nat.div_add_mod t₂.1 n
  rw [← hdiv₁, ← hdiv₂, hq_eq, hr]

private noncomputable def nonCoprimeEquiv {p n : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnc : ¬ Nat.Coprime p n) (d : Fin (p - 1)) :
    Fin (n * p) ≃ Fin n × Fin p :=
  Equiv.ofBijective (nonCoprimeFun hp.pos hn3 d)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨nonCoprimeFun_injective hp hp2 hn3 hnc d, by simp [Fintype.card_prod]⟩)

private lemma nonCoprimeEquiv_edge {p n : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hnc : ¬ Nat.Coprime p n) (d : Fin (p - 1)) (t : Fin (n * p)) :
    let hn0 : 0 < n := by omega
    let hnp : 0 < n * p := Nat.mul_pos hn0 hp.pos
    let e := dirCycleEdge hnp (nonCoprimeEquiv hp hp2 hn3 hnc d) t
    e.2.1 = cycSucc hn0 e.1.1 ∧
    (e.1.1.1 < n - 1 → e.2.2.1 = (e.1.2.1 + (d.1 + 1)) % p) ∧
    (e.1.1.1 = n - 1 → e.1.2.1 = (e.2.2.1 + (d.1 + 1)) % p) := by
  intro hn0 hnp e
  set q := t.1 / n
  set r := t.1 % n
  have ht_eq : t.1 = q * n + r := by
    have h := Nat.div_add_mod t.1 n
    rw [mul_comm] at h
    exact h.symm
  have hr_lt : r < n := Nat.mod_lt _ hn0
  have hq_lt : q < p := Nat.div_lt_of_lt_mul t.2
  have h1 : e.1.1.1 = r := rfl
  have hnext1 : e.2.1.1 = (t.1 + 1) % n := by
    change ((t.1 + 1) % (n * p)) % n = (t.1 + 1) % n
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right n p)
  have hcyc : e.2.1 = cycSucc hn0 e.1.1 := by
    ext
    change e.2.1.1 = (e.1.1.1 + 1) % n
    rw [hnext1, h1, mod_add_eq_add_mod]
  refine ⟨hcyc, ?_, ?_⟩
  · intro hr_lt'
    have hr_lt1 : r < n - 1 := hr_lt'
    have ht1_lt : t.1 + 1 < n * p := by
      have h1 : (q + 1) * n ≤ p * n := Nat.mul_le_mul_right n hq_lt
      have h2 : p * n = n * p := mul_comm p n
      have h3 : (q + 1) * n = q * n + n := by ring
      omega
    have htnext : (t.1 + 1) % (n * p) = t.1 + 1 := Nat.mod_eq_of_lt ht1_lt
    have hqnext : (t.1 + 1) / n = q := by
      have : t.1 + 1 = q * n + (r + 1) := by omega
      rw [this, mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt (by omega), add_zero]
    have hrnext : (t.1 + 1) % n = r + 1 := by
      have : t.1 + 1 = q * n + (r + 1) := by omega
      rw [this, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    change (nonCoprimeFun hp.pos hn3 d ⟨(t.1 + 1) % (n * p), Nat.mod_lt _ hnp⟩).2.1 =
      ((nonCoprimeFun hp.pos hn3 d t).2.1 + (d.1 + 1)) % p
    dsimp only [nonCoprimeFun]
    simp only [htnext, hqnext, hrnext]
    change (if r + 1 < n - 2 then ((q * (n - 2) + (r + 1)) * (d.1 + 1)) % p
        else if r + 1 = n - 2 then ((q + 1) * (n - 2) * (d.1 + 1)) % p
        else (((q + 1) * (n - 2) + 1) * (d.1 + 1)) % p) =
      ((if r < n - 2 then ((q * (n - 2) + r) * (d.1 + 1)) % p
        else if r = n - 2 then ((q + 1) * (n - 2) * (d.1 + 1)) % p
        else (((q + 1) * (n - 2) + 1) * (d.1 + 1)) % p) + (d.1 + 1)) % p
    by_cases h1r : r + 1 < n - 2
    · rw [if_pos h1r, if_pos (by omega), mod_add_eq_add_mod]
      congr 1; ring
    · by_cases h2r : r + 1 = n - 2
      · rw [if_neg h1r, if_pos h2r, if_pos (by omega), mod_add_eq_add_mod]
        have hEq : (q + 1) * (n - 2) = q * (n - 2) + (r + 1) := by
          rw [add_mul, one_mul, h2r]
        rw [hEq]; congr 1; ring
      · have hr_eq : r = n - 2 := by omega
        rw [if_neg h1r, if_neg h2r, if_neg (by omega), if_pos hr_eq, mod_add_eq_add_mod]
        congr 1; ring
  · intro hr_eq'
    have hr_eq : r = n - 1 := hr_eq'
    have ht1_eq : t.1 + 1 = (q + 1) * n := by
      rw [ht_eq, hr_eq, add_assoc, Nat.sub_add_cancel (by omega), add_mul, one_mul]
    have hrnext : ((t.1 + 1) % (n * p)) % n = 0 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right n p), ht1_eq, Nat.mul_mod_left]
    have hqnext : ((t.1 + 1) % (n * p)) / n = (q + 1) % p := by
      by_cases hqp : q + 1 = p
      · have : t.1 + 1 = n * p := by rw [ht1_eq, hqp, mul_comm]
        rw [this, Nat.mod_self, hqp, Nat.mod_self, Nat.zero_div]
      · have hlt : q + 1 < p := by omega
        have ht1_lt : t.1 + 1 < n * p := by
          rw [ht1_eq, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hlt hn0
        rw [Nat.mod_eq_of_lt ht1_lt, ht1_eq, Nat.mul_div_cancel _ hn0, Nat.mod_eq_of_lt hlt]
    change (nonCoprimeFun hp.pos hn3 d t).2.1 =
      ((nonCoprimeFun hp.pos hn3 d ⟨(t.1 + 1) % (n * p), Nat.mod_lt _ hnp⟩).2.1 + (d.1 + 1)) % p
    dsimp only [nonCoprimeFun]
    simp only [hqnext, hrnext]
    have h0lt : 0 < n - 2 := by omega
    rw [if_neg (by omega : ¬ r < n - 2), if_neg (by omega : ¬ r = n - 2), if_pos h0lt]
    rw [add_zero, mod_add_eq_add_mod]
    have hmod_q : ((q + 1) % p * (n - 2) * (d.1 + 1) + (d.1 + 1)) % p =
        (((q + 1) * (n - 2) + 1) * (d.1 + 1)) % p := by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [← zmod_natCast_eq_iff_modEq]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod]
      push_cast
      ring
    exact hmod_q.symm

private lemma nonCoprime_dist_ge {p n : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hn3 : 3 ≤ n) (hcop : ¬ Nat.Coprime p n) (d : Fin (p - 1))
    (hcard_eq : Fintype.card (Fin n × Fin p) = n * p)
    (i : Fin p) {a b : ℕ} (ha : a < n - 2) (hb : b < n - 2) (hab : a ≠ b) :
    let f := (finCongr hcard_eq).trans (nonCoprimeEquiv hp hp2 hn3 hcop d)
    p ≤ cycDistFin (Fintype.card (Fin n × Fin p))
      (f.symm (⟨a, lt_of_lt_of_le ha (by omega)⟩, i))
      (f.symm (⟨b, lt_of_lt_of_le hb (by omega)⟩, i)) := by
  intro f
  have ha' : a < n := lt_of_lt_of_le ha (by omega)
  have hb' : b < n := lt_of_lt_of_le hb (by omega)
  set t₁ := f.symm (⟨a, ha'⟩, i)
  set t₂ := f.symm (⟨b, hb'⟩, i)
  have h1_val : nonCoprimeEquiv hp hp2 hn3 hcop d (finCongr hcard_eq t₁) = (⟨a, ha'⟩, i) :=
    f.apply_symm_apply (⟨a, ha'⟩, i)
  have h2_val : nonCoprimeEquiv hp hp2 hn3 hcop d (finCongr hcard_eq t₂) = (⟨b, hb'⟩, i) :=
    f.apply_symm_apply (⟨b, hb'⟩, i)
  have hr1 : t₁.1 % n = a := by
    have := congrArg (fun x => x.1.1) h1_val
    simpa [nonCoprimeEquiv, nonCoprimeFun, finCongr] using this
  have hr2 : t₂.1 % n = b := by
    have := congrArg (fun x => x.1.1) h2_val
    simpa [nonCoprimeEquiv, nonCoprimeFun, finCongr] using this
  set q₁ := t₁.1 / n
  set q₂ := t₂.1 / n
  have ht₁_lt : t₁.1 < n * p := lt_of_lt_of_eq t₁.2 hcard_eq
  have ht₂_lt : t₂.1 < n * p := lt_of_lt_of_eq t₂.2 hcard_eq
  have hq₁_lt : q₁ < p := Nat.div_lt_of_lt_mul ht₁_lt
  have hq₂_lt : q₂ < p := Nat.div_lt_of_lt_mul ht₂_lt
  have ht1_eq : t₁.1 = q₁ * n + a := by
    have h := Nat.div_add_mod t₁.1 n
    rw [mul_comm, hr1] at h
    exact h.symm
  have ht2_eq : t₂.1 = q₂ * n + b := by
    have h := Nat.div_add_mod t₂.1 n
    rw [mul_comm, hr2] at h
    exact h.symm
  set s₁ := q₁ * (n - 2) + a
  set s₂ := q₂ * (n - 2) + b
  have hs1_mod : (s₁ * (d.1 + 1)) % p = i.1 := by
    have := congrArg (fun x => x.2.1) h1_val
    dsimp [nonCoprimeEquiv, nonCoprimeFun, finCongr] at this
    rw [hr1, if_pos ha] at this
    exact this
  have hs2_mod : (s₂ * (d.1 + 1)) % p = i.1 := by
    have := congrArg (fun x => x.2.1) h2_val
    dsimp [nonCoprimeEquiv, nonCoprimeFun, finCongr] at this
    rw [hr2, if_pos hb] at this
    exact this
  haveI : Fact p.Prime := ⟨hp⟩
  have hsmod : s₁ % p = s₂ % p := by
    have hz := zmod_natCast_eq_iff_modEq.mpr (hs1_mod.trans hs2_mod.symm)
    push_cast at hz
    exact zmod_natCast_eq_iff_modEq.mp (mul_right_cancel₀ (step_ne_zero_zmod hp d) hz)
  have hne_t : t₁.1 ≠ t₂.1 := by
    intro hEq; exact hab (by rw [← hr1, ← hr2, hEq])
  have hmul1 : q₁ * n = q₁ * (n - 2) + 2 * q₁ := by
    have hn_eq : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn_eq]
    ring
  have hmul2 : q₂ * n = q₂ * (n - 2) + 2 * q₂ := by
    have hn_eq : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn_eq]
    ring
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · rw [cycDistFin_of_lt hlt]
    have hq_le : q₁ ≤ q₂ := by
      by_contra hltq; push_neg at hltq
      have h1 : (q₂ + 1) * n ≤ q₁ * n := Nat.mul_le_mul_right n hltq
      have h2 : (q₂ + 1) * n = q₂ * n + n := by ring
      omega
    have hs_lt : s₁ < s₂ := by
      rcases eq_or_lt_of_le hq_le with hqeq | hqlt
      · dsimp only [s₁, s₂]
        rw [hqeq] at ht1_eq ⊢
        omega
      · have h1 : (q₁ + 1) * (n - 2) ≤ q₂ * (n - 2) := Nat.mul_le_mul_right (n - 2) hqlt
        have h2 : (q₁ + 1) * (n - 2) = q₁ * (n - 2) + (n - 2) := by ring
        omega
    have hge : s₂ - s₁ ≤ t₂.1 - t₁.1 := by
      have : t₂.1 - t₁.1 + 2 * q₁ = (s₂ - s₁) + 2 * q₂ := by omega
      omega
    have hp_le : p ≤ s₂ - s₁ :=
      nat_ge_of_dvd_of_pos (by omega) (dvd_sub_of_mod_eq hs_lt.le hsmod.symm)
    exact hp_le.trans hge
  · rw [cycDistFin_of_gt hgt]
    have hq_le : q₂ ≤ q₁ := by
      by_contra hltq; push_neg at hltq
      have h1 : (q₁ + 1) * n ≤ q₂ * n := Nat.mul_le_mul_right n hltq
      have h2 : (q₁ + 1) * n = q₁ * n + n := by ring
      omega
    have hs_lt : s₂ < s₁ := by
      rcases eq_or_lt_of_le hq_le with hqeq | hqlt
      · dsimp only [s₁, s₂]
        rw [hqeq] at ht2_eq ⊢
        omega
      · have h1 : (q₂ + 1) * (n - 2) ≤ q₁ * (n - 2) := Nat.mul_le_mul_right (n - 2) hqlt
        have h2 : (q₂ + 1) * (n - 2) = q₂ * (n - 2) + (n - 2) := by ring
        omega
    have hs1_lt : s₁ < (n - 2) * p := by
      have h1 : (q₁ + 1) * (n - 2) ≤ p * (n - 2) := Nat.mul_le_mul_right (n - 2) hq₁_lt
      have h2 : p * (n - 2) = (n - 2) * p := mul_comm p (n - 2)
      have h3 : (q₁ + 1) * (n - 2) = q₁ * (n - 2) + (n - 2) := by ring
      omega
    have hd1 : p ∣ s₁ - s₂ := dvd_sub_of_mod_eq hs_lt.le hsmod
    have hd2 : p ∣ (n - 2) * p := dvd_mul_left p (n - 2)
    have hd3 : p ∣ (n - 2) * p - (s₁ - s₂) := Nat.dvd_sub' hd2 hd1
    have hp_le : p ≤ (n - 2) * p - (s₁ - s₂) :=
      nat_ge_of_dvd_of_pos (by omega) hd3
    have hnp_eq : n * p = (n - 2) * p + 2 * p := by
      have hn_eq : n = (n - 2) + 2 := by omega
      conv_lhs => rw [hn_eq]
      ring
    have hge : (n - 2) * p - (s₁ - s₂) ≤ Fintype.card (Fin n × Fin p) - (t₁.1 - t₂.1) := by
      omega
    exact hp_le.trans hge

end NonCoprimeCase

/-- **Lemma 4.4 of Osthus–Staden**: unwinding a `p`-fold blow-up of the
`n`-cycle into `p - 1` edge-disjoint directed Hamilton cycles with pairwise
cyclic distance at least `p` along constant second coordinates. -/
theorem lemma44 : Lemma44Statement := by
  intro p n hp hp2 hn3
  have hn0 : 0 < n := by omega
  have hnp0 : 0 < n * p := Nat.mul_pos hn0 hp.pos
  have hcard_eq : Fintype.card (Fin n × Fin p) = n * p := by
    simp [Fintype.card_prod]
  have hcard_pos : 0 < Fintype.card (Fin n × Fin p) := by omega
  have hcard3 : 3 ≤ Fintype.card (Fin n × Fin p) := by
    have : 9 ≤ n * p := by nlinarith
    omega
  by_cases hcop : Nat.Coprime p n
  · -- Case (i): p coprime to n
    let f : Fin (p - 1) → Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p :=
      fun d => (finCongr hcard_eq).trans (coprimeEquiv hp hn0 hcop d)
    let C : Fin (p - 1) → Finset ((Fin n × Fin p) × (Fin n × Fin p)) :=
      fun d => Finset.univ.image (dirCycleEdge hcard_pos (f d))
    have hC_eq_f0 : ∀ d : Fin (p - 1),
        C d = Finset.univ.image (dirCycleEdge hnp0 (coprimeEquiv hp hn0 hcop d)) := by
      intro d
      ext e
      simp only [C, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨finCongr hcard_eq t, ?_⟩
        simp [dirCycleEdge, f, finCongr, hcard_eq]
      · rintro ⟨t, rfl⟩
        refine ⟨(finCongr hcard_eq).symm t, ?_⟩
        simp [dirCycleEdge, f, finCongr, hcard_eq]
    have hEdgeChar : ∀ (d : Fin (p - 1)) (e : (Fin n × Fin p) × (Fin n × Fin p)),
        e ∈ C d →
        e.2.1 = cycSucc hn0 e.1.1 ∧ e.2.2.1 = (e.1.2.1 + (d.1 + 1)) % p := by
      intro d e he
      rw [hC_eq_f0 d, mem_image] at he
      rcases he with ⟨t, _, rfl⟩
      exact coprimeEquiv_edge hp hn0 hcop d t
    refine ⟨C, ?_, ?_, ?_⟩
    · intro d
      refine ⟨hcard3, ?_, f d, rfl⟩
      intro e he
      classical
      rw [cycleBlowUp, mem_filter]
      exact ⟨mem_univ _, (hEdgeChar d e he).1⟩
    · intro d₁ d₂ hne
      rw [disjoint_left]
      intro e he₁ he₂
      have h1 := (hEdgeChar d₁ e he₁).2
      have h2 := (hEdgeChar d₂ e he₂).2
      have heq : (e.1.2.1 + (d₁.1 + 1)) % p = (e.1.2.1 + (d₂.1 + 1)) % p := h1.symm.trans h2
      haveI : Fact p.Prime := ⟨hp⟩
      have hz := zmod_natCast_eq_iff_modEq.mpr heq
      push_cast at hz
      have hdz : (d₁.1 : ZMod p) = (d₂.1 : ZMod p) :=
        add_right_cancel (add_left_cancel hz)
      have hdm := zmod_natCast_eq_iff_modEq.mp hdz
      rw [Nat.mod_eq_of_lt (by omega : d₁.1 < p), Nat.mod_eq_of_lt (by omega : d₂.1 < p)] at hdm
      exact hne (Fin.ext hdm)
    · intro d
      refine ⟨f d, hcard_pos, rfl, ?_, fun hnc => absurd hcop hnc⟩
      intro _ i j j' hj hj' hjj'
      exact ⟨coprime_dist_ge hp hn0 hcop d hcard_eq i hj hj' hjj',
             coprime_dist_ge hp hn0 hcop d hcard_eq i hj' hj hjj'.symm⟩
  · -- Case (ii): ¬ Nat.Coprime p n
    let f : Fin (p - 1) → Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p :=
      fun d => (finCongr hcard_eq).trans (nonCoprimeEquiv hp hp2 hn3 hcop d)
    let C : Fin (p - 1) → Finset ((Fin n × Fin p) × (Fin n × Fin p)) :=
      fun d => Finset.univ.image (dirCycleEdge hcard_pos (f d))
    have hC_eq_f0 : ∀ d : Fin (p - 1),
        C d = Finset.univ.image (dirCycleEdge hnp0 (nonCoprimeEquiv hp hp2 hn3 hcop d)) := by
      intro d
      ext e
      simp only [C, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨finCongr hcard_eq t, ?_⟩
        simp [dirCycleEdge, f, finCongr, hcard_eq]
      · rintro ⟨t, rfl⟩
        refine ⟨(finCongr hcard_eq).symm t, ?_⟩
        simp [dirCycleEdge, f, finCongr, hcard_eq]
    have hEdgeChar : ∀ (d : Fin (p - 1)) (e : (Fin n × Fin p) × (Fin n × Fin p)),
        e ∈ C d →
        e.2.1 = cycSucc hn0 e.1.1 ∧
        (e.1.1.1 < n - 1 → e.2.2.1 = (e.1.2.1 + (d.1 + 1)) % p) ∧
        (e.1.1.1 = n - 1 → e.1.2.1 = (e.2.2.1 + (d.1 + 1)) % p) := by
      intro d e he
      rw [hC_eq_f0 d, mem_image] at he
      rcases he with ⟨t, _, rfl⟩
      exact nonCoprimeEquiv_edge hp hp2 hn3 hcop d t
    refine ⟨C, ?_, ?_, ?_⟩
    · intro d
      refine ⟨hcard3, ?_, f d, rfl⟩
      intro e he
      classical
      rw [cycleBlowUp, mem_filter]
      exact ⟨mem_univ _, (hEdgeChar d e he).1⟩
    · intro d₁ d₂ hne
      rw [disjoint_left]
      intro e he₁ he₂
      have h1 := hEdgeChar d₁ e he₁
      have h2 := hEdgeChar d₂ e he₂
      haveI : Fact p.Prime := ⟨hp⟩
      have hdm : d₁.1 % p = d₂.1 % p := by
        by_cases hlast : e.1.1.1 = n - 1
        · have heq := (h1.2.2 hlast).symm.trans (h2.2.2 hlast)
          have hz := zmod_natCast_eq_iff_modEq.mpr heq
          push_cast at hz
          exact zmod_natCast_eq_iff_modEq.mp (add_right_cancel (add_left_cancel hz))
        · have hlt : e.1.1.1 < n - 1 := by have := e.1.1.2; omega
          have heq := (h1.2.1 hlt).symm.trans (h2.2.1 hlt)
          have hz := zmod_natCast_eq_iff_modEq.mpr heq
          push_cast at hz
          exact zmod_natCast_eq_iff_modEq.mp (add_right_cancel (add_left_cancel hz))
      rw [Nat.mod_eq_of_lt (by omega : d₁.1 < p), Nat.mod_eq_of_lt (by omega : d₂.1 < p)] at hdm
      exact hne (Fin.ext hdm)
    · intro d
      refine ⟨f d, hcard_pos, rfl, fun hc => absurd hc hcop, ?_⟩
      intro _ i j j' hj hj' hjj'
      exact ⟨nonCoprime_dist_ge hp hp2 hn3 hcop d hcard_eq i hj hj' hjj',
             nonCoprime_dist_ge hp hp2 hn3 hcop d hcard_eq i hj' hj hjj'.symm⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Unwind.Main
