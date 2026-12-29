import ErdosFaberLovasz.Specs.Thm39DirCoverAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Tillson

open ErdosFaberLovasz.Specs.Thm39DirCoverAux

/-!
# Tillson's Directed Hamilton Path Decomposition of $K_m^*$ ($m \ge 8$)

We prove `TillsonDecompStatement`: for every $m \ge 8$, the complete symmetric digraph $K_m^*$
can be covered (in fact partitioned) by $m$ directed Hamilton paths.

* **Even $m = 2k$ ($k \ge 4$)**: Classic cyclic Walecki zigzag paths on $\mathbb{Z}_{2k}$,
  $p_i(s) = (i + a_s) \bmod 2k$, where $a = (0, 1, -1, 2, -2, \dots, -(k-1), k)$.
* **Odd $m = 2k + 1$ ($k \ge 4$)**: Start from Walecki's decomposition of $K_{2k+1}^*$ on
  $\mathbb{Z}_{2k} \cup \{\infty\}$ into $2k$ directed Hamilton cycles $C_0^+, \dots, C_{k-1}^+$
  and $C_0^-, \dots, C_{k-1}^-$. Delete one edge from each of $C_1^+, \dots, C_{k-1}^+$
  (namely $(i+k+1) \to (i+k)$), one edge from each of $C_2^-, \dots, C_{k-1}^-$
  (namely $(i+1) \to i$), and $(\infty \to k)$ from $C_0^-$, yielding $2k - 2$ directed
  Hamilton paths. The remaining subgraph $C_0^+ \cup C_1^-$ together with all $2k - 2$ deleted
  edges decomposes explicitly into three directed Hamilton paths $P_0, P_1, P_2$.
-/

section ModHelpers

lemma mod_of_lt_two_mul {n a : ℕ} (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a = n + (a - n) := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

lemma mod_add_cancel_left {n i a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (i + a) % n = (i + b) % n) : a = b := by
  have hi : i % n < n := Nat.mod_lt _ (by omega)
  have h1 : (i + a) % n = (i % n + a) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (i + b) % n = (i % n + b) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have h1' : (i % n + a) % n = if i % n + a < n then i % n + a else i % n + a - n :=
    mod_of_lt_two_mul (by omega)
  have h2' : (i % n + b) % n = if i % n + b < n then i % n + b else i % n + b - n :=
    mod_of_lt_two_mul (by omega)
  rw [h1, h2, h1', h2'] at h
  split_ifs at h <;> omega

lemma mod_sub_pos {n x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    1 ≤ (y + n - x) % n := by
  rw [mod_of_lt_two_mul (by omega)]
  split_ifs <;> omega

lemma mod_sub_add_cancel {n x w : ℕ} (hx : x < n) (hw : w < n) :
    ((x + n - w) % n + w) % n = x := by
  have h1 : (x + n - w) % n = if x + n - w < n then x + n - w else x + n - w - n :=
    mod_of_lt_two_mul (by omega)
  rw [h1]
  split_ifs
  · rw [mod_of_lt_two_mul (by omega)]; split_ifs <;> omega
  · rw [mod_of_lt_two_mul (by omega)]; split_ifs <;> omega

lemma mod_add_sub_cancel {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + (y + n - x) % n) % n = y := by
  have h1 : (y + n - x) % n = if y + n - x < n then y + n - x else y + n - x - n :=
    mod_of_lt_two_mul (by omega)
  rw [h1]
  split_ifs
  · rw [mod_of_lt_two_mul (by omega)]; split_ifs <;> omega
  · rw [mod_of_lt_two_mul (by omega)]; split_ifs <;> omega

lemma mod_two_mul_lt_half {k i1 i2 a1 a2 : ℕ}
    (hi1 : i1 < 2 * k) (hi2 : i2 < 2 * k) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (h : (2 * i1 + a1) % (2 * k) = (2 * i2 + a2) % (2 * k))
    (hne : i1 ≠ i2) (hge : ¬ i1 < k) : i2 < k := by
  have h1 : (2 * i1 + a1) % (2 * k) = 2 * i1 + a1 - 2 * k := by
    rw [mod_of_lt_two_mul (by omega)]; split_ifs <;> omega
  rw [h1, mod_of_lt_two_mul (by omega)] at h
  split_ifs at h <;> omega

end ModHelpers

section WaleckiBase

/-- The Walecki zigzag sequence on `0, ..., 2k - 1`:
`0, 1, 2k-1, 2, 2k-2, ..., k+1, k`. -/
def wBase (k s : ℕ) : ℕ :=
  if s = 0 then 0
  else if s % 2 = 1 then (s + 1) / 2
  else 2 * k - s / 2

lemma wBase_lt {k s : ℕ} (hs : s < 2 * k) : wBase k s < 2 * k := by
  unfold wBase
  split_ifs <;> omega

lemma wBase_inj {k s₁ s₂ : ℕ} (h1 : s₁ < 2 * k) (h2 : s₂ < 2 * k)
    (heq : wBase k s₁ = wBase k s₂) : s₁ = s₂ := by
  unfold wBase at heq
  split_ifs at heq <;> omega

lemma wBase_zero (k : ℕ) : wBase k 0 = 0 := by simp [wBase]
lemma wBase_one (k : ℕ) : wBase k 1 = 1 := by simp [wBase]
lemma wBase_two (k : ℕ) : wBase k 2 = 2 * k - 1 := by simp [wBase]
lemma wBase_three (k : ℕ) : wBase k 3 = 2 := by simp [wBase]
lemma wBase_four (k : ℕ) : wBase k 4 = 2 * k - 2 := by simp [wBase]
lemma wBase_five (k : ℕ) : wBase k 5 = 3 := by simp [wBase]

lemma wBase_last {k : ℕ} (hk : 1 ≤ k) : wBase k (2 * k - 1) = k := by
  unfold wBase
  have h1 : 2 * k - 1 ≠ 0 := by omega
  have h2 : (2 * k - 1) % 2 = 1 := by omega
  simp [h1, h2]; omega

lemma wBase_penult {k : ℕ} (hk : 2 ≤ k) : wBase k (2 * k - 2) = k + 1 := by
  unfold wBase
  have h1 : 2 * k - 2 ≠ 0 := by omega
  have h2 : (2 * k - 2) % 2 ≠ 1 := by omega
  simp [h1, h2]; omega

/-- Every nonzero step `d ∈ {1, ..., 2k - 1}` occurs as a consecutive difference
`(wBase k (s + 1) - wBase k s) mod 2k`. -/
lemma wBase_diff {k d : ℕ} (hd0 : 1 ≤ d) (hd : d < 2 * k) :
    ∃ s : ℕ, ∃ _ : s + 1 < 2 * k,
      (wBase k s + d) % (2 * k) = wBase k (s + 1) := by
  by_cases hodd : d % 2 = 1
  · refine ⟨d - 1, by omega, ?_⟩
    have h1 : d - 1 + 1 = d := by omega
    rw [h1]
    unfold wBase
    by_cases hd1 : d = 1
    · subst hd1
      have : (0 + 1) % (2 * k) = 1 := Nat.mod_eq_of_lt (by omega)
      simpa using this
    · have ha : d - 1 ≠ 0 := by omega
      have hb : (d - 1) % 2 ≠ 1 := by omega
      have hc : d ≠ 0 := by omega
      simp only [ha, hb, hc, hodd, ↓reduceIte]
      have hsum : 2 * k - (d - 1) / 2 + d = 2 * k + (d + 1) / 2 := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  · refine ⟨2 * k - d - 1, by omega, ?_⟩
    have h1 : 2 * k - d - 1 + 1 = 2 * k - d := by omega
    rw [h1]
    unfold wBase
    have ha : 2 * k - d - 1 ≠ 0 := by omega
    have hb : (2 * k - d - 1) % 2 = 1 := by omega
    have hc : 2 * k - d ≠ 0 := by omega
    have hce : (2 * k - d) % 2 ≠ 1 := by omega
    simp only [ha, hb, hc, hce, ↓reduceIte]
    have hsum : (2 * k - d - 1 + 1) / 2 + d = 2 * k - (2 * k - d) / 2 := by omega
    rw [hsum]
    exact Nat.mod_eq_of_lt (by omega)

/-- For any `s < 2k - 1`, `wBase k s + wBase k (s + 1) ≡ 0` or `1 (mod 2k)`. -/
lemma wBase_adj_sum {k s : ℕ} (hs : s + 1 < 2 * k) :
    (wBase k s + wBase k (s + 1)) % (2 * k) = 1 ∨
    (wBase k s + wBase k (s + 1)) % (2 * k) = 0 := by
  by_cases hs0 : s = 0
  · subst hs0
    left
    rw [wBase_zero, wBase_one]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold wBase
    by_cases hodd : s % 2 = 1
    · right
      have hs1 : s + 1 ≠ 0 := by omega
      have hs1e : (s + 1) % 2 ≠ 1 := by omega
      simp only [hs0, hodd, hs1, hs1e, ↓reduceIte]
      have hsum : (s + 1) / 2 + (2 * k - (s + 1) / 2) = 2 * k := by omega
      rw [hsum, Nat.mod_self]
    · left
      have hs1 : s + 1 ≠ 0 := by omega
      have hs1o : (s + 1) % 2 = 1 := by omega
      simp only [hs0, hodd, hs1, hs1o, ↓reduceIte]
      have hsum : 2 * k - s / 2 + (s + 1 + 1) / 2 = 2 * k + 1 := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)

/-- Helper to build an `Equiv.Perm (Fin n)` from an injective function `Fin n → Fin n`. -/
noncomputable def permOfInj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

lemma permOfInj_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) (x : Fin n) :
    permOfInj f hf x = f x := rfl

end WaleckiBase

section EvenCase

/-- Cyclic translate of `wBase k` by `i` on `Fin (2 * k)`. -/
def evenPathFn (k : ℕ) (hk : 1 ≤ k) (i s : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(i.val + wBase k s.val) % (2 * k), Nat.mod_lt _ (by omega)⟩

lemma evenPathFn_inj (k : ℕ) (hk : 1 ≤ k) (i : Fin (2 * k)) :
    Function.Injective (evenPathFn k hk i) := by
  intro s₁ s₂ h
  have hval : (i.val + wBase k s₁.val) % (2 * k) = (i.val + wBase k s₂.val) % (2 * k) :=
    congrArg Fin.val h
  have heq := mod_add_cancel_left (wBase_lt s₁.isLt) (wBase_lt s₂.isLt) hval
  exact Fin.ext (wBase_inj s₁.isLt s₂.isLt heq)

/-- Even case: for every `k ≥ 1`, `K_{2k}^*` is covered by `2k` directed Hamilton paths. -/
lemma tillson_even (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : Fin (2 * k) → Equiv.Perm (Fin (2 * k)),
      ∀ x y : Fin (2 * k), x ≠ y →
        ∃ i : Fin (2 * k), ∃ s : ℕ, ∃ hs : s + 1 < 2 * k,
          p i ⟨s, by omega⟩ = x ∧ p i ⟨s + 1, hs⟩ = y := by
  refine ⟨fun i => permOfInj (evenPathFn k hk i) (evenPathFn_inj k hk i), ?_⟩
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  let d := (y.val + 2 * k - x.val) % (2 * k)
  have hd0 : 1 ≤ d := mod_sub_pos x.isLt y.isLt hne
  have hd : d < 2 * k := Nat.mod_lt _ (by omega)
  obtain ⟨s, hs, hdiff⟩ := wBase_diff hd0 hd
  let iVal := (x.val + 2 * k - wBase k s) % (2 * k)
  have hmod1 : (iVal + wBase k s) % (2 * k) = x.val :=
    mod_sub_add_cancel x.isLt (wBase_lt (by omega))
  have hmod2 : (x.val + d) % (2 * k) = y.val :=
    mod_add_sub_cancel x.isLt y.isLt
  refine ⟨⟨iVal, Nat.mod_lt _ (by omega)⟩, s, hs, ?_, ?_⟩
  · apply Fin.ext
    simp only [permOfInj_apply, evenPathFn]
    exact hmod1
  · apply Fin.ext
    simp only [permOfInj_apply, evenPathFn]
    calc
      (iVal + wBase k (s + 1)) % (2 * k)
          = (iVal + (wBase k s + d) % (2 * k)) % (2 * k) := by rw [hdiff]
      _ = ((iVal + wBase k s) % (2 * k) + d) % (2 * k) := by
          rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.mod_add_mod]
      _ = (x.val + d) % (2 * k) := by rw [hmod1]
      _ = y.val := hmod2

end EvenCase

section OddCase

variable {k : ℕ}

/-- Every ordered pair `(x, y)` in `{0, ..., 2k - 1}` with `x ≠ y` is covered either by a forward
Walecki path `C_i^+` (`0 ≤ i < k`) or by a backward Walecki path `C_i^-` (`0 ≤ i < k`). -/
lemma walecki_pair_cover (hk : 1 ≤ k) (x y : ℕ) (hx : x < 2 * k) (hy : y < 2 * k) (hxy : x ≠ y) :
    (∃ i < k, ∃ s : ℕ, s + 1 < 2 * k ∧
      (i + wBase k s) % (2 * k) = x ∧ (i + wBase k (s + 1)) % (2 * k) = y) ∨
    (∃ i < k, ∃ s : ℕ, s + 1 < 2 * k ∧
      (i + wBase k (s + 1)) % (2 * k) = x ∧ (i + wBase k s) % (2 * k) = y) := by
  let d1 := (y + 2 * k - x) % (2 * k)
  have hd1_pos : 1 ≤ d1 := mod_sub_pos hx hy hxy
  have hd1_lt : d1 < 2 * k := Nat.mod_lt _ (by omega)
  obtain ⟨s1, hs1, hdiff1⟩ := wBase_diff hd1_pos hd1_lt
  let i1 := (x + 2 * k - wBase k s1) % (2 * k)
  have hi1_lt : i1 < 2 * k := Nat.mod_lt _ (by omega)
  have hx1 : (i1 + wBase k s1) % (2 * k) = x :=
    mod_sub_add_cancel hx (wBase_lt (by omega))
  have hy1 : (i1 + wBase k (s1 + 1)) % (2 * k) = y := by
    have h1 : (x + d1) % (2 * k) = y := mod_add_sub_cancel hx hy
    calc (i1 + wBase k (s1 + 1)) % (2 * k)
        = (i1 + (wBase k s1 + d1) % (2 * k)) % (2 * k) := by rw [hdiff1]
      _ = ((i1 + wBase k s1) % (2 * k) + d1) % (2 * k) := by
          rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.mod_add_mod]
      _ = y := by rw [hx1, h1]
  by_cases hi1 : i1 < k
  · exact Or.inl ⟨i1, hi1, s1, hs1, hx1, hy1⟩
  · let d2 := (x + 2 * k - y) % (2 * k)
    have hd2_pos : 1 ≤ d2 := mod_sub_pos hy hx (Ne.symm hxy)
    have hd2_lt : d2 < 2 * k := Nat.mod_lt _ (by omega)
    obtain ⟨s2, hs2, hdiff2⟩ := wBase_diff hd2_pos hd2_lt
    let i2 := (y + 2 * k - wBase k s2) % (2 * k)
    have hi2_lt : i2 < 2 * k := Nat.mod_lt _ (by omega)
    have hy2 : (i2 + wBase k s2) % (2 * k) = y :=
      mod_sub_add_cancel hy (wBase_lt (by omega))
    have hx2 : (i2 + wBase k (s2 + 1)) % (2 * k) = x := by
      have h2 : (y + d2) % (2 * k) = x := mod_add_sub_cancel hy hx
      calc (i2 + wBase k (s2 + 1)) % (2 * k)
          = (i2 + (wBase k s2 + d2) % (2 * k)) % (2 * k) := by rw [hdiff2]
        _ = ((i2 + wBase k s2) % (2 * k) + d2) % (2 * k) := by
            rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.mod_add_mod]
        _ = x := by rw [hy2, h2]
    have hsum1 : (2 * i1 + (wBase k s1 + wBase k (s1 + 1)) % (2 * k)) % (2 * k) = (x + y) % (2 * k) := by
      rw [Nat.add_mod_mod]
      have : 2 * i1 + (wBase k s1 + wBase k (s1 + 1)) =
             (i1 + wBase k s1) + (i1 + wBase k (s1 + 1)) := by omega
      rw [this, Nat.add_mod, hx1, hy1]
    have hsum2 : (2 * i2 + (wBase k s2 + wBase k (s2 + 1)) % (2 * k)) % (2 * k) = (x + y) % (2 * k) := by
      rw [Nat.add_mod_mod]
      have : 2 * i2 + (wBase k s2 + wBase k (s2 + 1)) =
             (i2 + wBase k s2) + (i2 + wBase k (s2 + 1)) := by omega
      rw [this, Nat.add_mod, hy2, hx2, Nat.add_comm]
    have hne : i1 ≠ i2 := by
      intro heq
      have hx1' : (i2 + wBase k s1) % (2 * k) = (i2 + wBase k (s2 + 1)) % (2 * k) :=
        calc (i2 + wBase k s1) % (2 * k) = (i1 + wBase k s1) % (2 * k) := by rw [heq]
          _ = x := hx1
          _ = (i2 + wBase k (s2 + 1)) % (2 * k) := hx2.symm
      have hy1' : (i2 + wBase k (s1 + 1)) % (2 * k) = (i2 + wBase k s2) % (2 * k) :=
        calc (i2 + wBase k (s1 + 1)) % (2 * k) = (i1 + wBase k (s1 + 1)) % (2 * k) := by rw [heq]
          _ = y := hy1
          _ = (i2 + wBase k s2) % (2 * k) := hy2.symm
      have hw1 := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt hs2) hx1'
      have hw2 := mod_add_cancel_left (wBase_lt hs1) (wBase_lt (by omega)) hy1'
      have h1 := wBase_inj (by omega) hs2 hw1
      have h2 := wBase_inj hs1 (by omega) hw2
      omega
    have hpar1 := wBase_adj_sum hs1
    have hpar2 := wBase_adj_sum hs2
    have hi2 : i2 < k := by
      have ha1 : (wBase k s1 + wBase k (s1 + 1)) % (2 * k) ≤ 1 := by omega
      have ha2 : (wBase k s2 + wBase k (s2 + 1)) % (2 * k) ≤ 1 := by omega
      exact mod_two_mul_lt_half hi1_lt hi2_lt ha1 ha2 (hsum1.trans hsum2.symm) hne hi1
    exact Or.inr ⟨i2, hi2, s2, hs2, hx2, hy2⟩

/-- Forward Walecki path `P_i^+` (for `1 ≤ i < k`):
`i + k, 2k, i + wBase k 0, ..., i + wBase k (2k - 2)`. -/
def pathPosFn (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (t : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨if t.val = 0 then (i + k) % (2 * k)
   else if t.val = 1 then 2 * k
   else (i + wBase k (t.val - 2)) % (2 * k),
   by
     split_ifs
     · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
     · omega
     · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩

lemma pathPosFn_inj (k : ℕ) (hk : 1 ≤ k) (i : ℕ) : Function.Injective (pathPosFn k hk i) := by
  intro t₁ t₂ h
  have hval : (pathPosFn k hk i t₁).val = (pathPosFn k hk i t₂).val := congrArg Fin.val h
  simp only [pathPosFn] at hval
  have hmod_lt : ∀ a, a % (2 * k) < 2 * k := fun a => Nat.mod_lt _ (by omega)
  by_cases h10 : t₁.val = 0 <;> by_cases h20 : t₂.val = 0
  · exact Fin.ext (by omega)
  · by_cases h21 : t₂.val = 1
    · rw [if_pos h10, if_neg h20, if_pos h21] at hval
      have := hmod_lt (i + k); omega
    · rw [if_pos h10, if_neg h20, if_neg h21] at hval
      have hval' : (i + wBase k (2 * k - 1)) % (2 * k) = (i + wBase k (t₂.val - 2)) % (2 * k) := by
        rw [wBase_last hk]; exact hval
      have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) hval'
      have := wBase_inj (by omega) (by omega) heq; omega
  · by_cases h11 : t₁.val = 1
    · rw [if_neg h10, if_pos h11, if_pos h20] at hval
      have := hmod_lt (i + k); omega
    · rw [if_neg h10, if_neg h11, if_pos h20] at hval
      have hval' : (i + wBase k (t₁.val - 2)) % (2 * k) = (i + wBase k (2 * k - 1)) % (2 * k) := by
        rw [wBase_last hk]; exact hval
      have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) hval'
      have := wBase_inj (by omega) (by omega) heq; omega
  · by_cases h11 : t₁.val = 1 <;> by_cases h21 : t₂.val = 1
    · exact Fin.ext (by omega)
    · rw [if_neg h10, if_pos h11, if_neg h20, if_neg h21] at hval
      have := hmod_lt (i + wBase k (t₂.val - 2)); omega
    · rw [if_neg h10, if_neg h11, if_neg h20, if_pos h21] at hval
      have := hmod_lt (i + wBase k (t₁.val - 2)); omega
    · rw [if_neg h10, if_neg h11, if_neg h20, if_neg h21] at hval
      have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) hval
      have := wBase_inj (by omega) (by omega) heq
      exact Fin.ext (by omega)

/-- Backward Walecki path `P_i^-` (for `2 ≤ i < k`):
`i, 2k, i + wBase k (2k - 1), ..., i + wBase k 1`. -/
def pathNegFn (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (t : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨if t.val = 0 then i % (2 * k)
   else if t.val = 1 then 2 * k
   else (i + wBase k (2 * k + 1 - t.val)) % (2 * k),
   by
     split_ifs
     · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
     · omega
     · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩

lemma pathNegFn_inj (k : ℕ) (hk : 1 ≤ k) (i : ℕ) : Function.Injective (pathNegFn k hk i) := by
  intro t₁ t₂ h
  have hval : (pathNegFn k hk i t₁).val = (pathNegFn k hk i t₂).val := congrArg Fin.val h
  simp only [pathNegFn] at hval
  have hmod_lt : ∀ a, a % (2 * k) < 2 * k := fun a => Nat.mod_lt _ (by omega)
  by_cases h10 : t₁.val = 0 <;> by_cases h20 : t₂.val = 0
  · exact Fin.ext (by omega)
  · by_cases h21 : t₂.val = 1
    · rw [if_pos h10, if_neg h20, if_pos h21] at hval
      have := hmod_lt i; omega
    · rw [if_pos h10, if_neg h20, if_neg h21] at hval
      have hval' : (i + wBase k 0) % (2 * k) = (i + wBase k (2 * k + 1 - t₂.val)) % (2 * k) := by
        rw [wBase_zero, Nat.add_zero]; exact hval
      have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) hval'
      have := wBase_inj (by omega) (by omega) heq; omega
  · by_cases h11 : t₁.val = 1
    · rw [if_neg h10, if_pos h11, if_pos h20] at hval
      have := hmod_lt i; omega
    · rw [if_neg h10, if_neg h11, if_pos h20] at hval
      have hval' : (i + wBase k (2 * k + 1 - t₁.val)) % (2 * k) = (i + wBase k 0) % (2 * k) := by
        simpa [wBase_zero] using hval
      have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) hval'
      have := wBase_inj (by omega) (by omega) heq; omega
  · by_cases h11 : t₁.val = 1 <;> by_cases h21 : t₂.val = 1
    · exact Fin.ext (by omega)
    · rw [if_neg h10, if_pos h11, if_neg h20, if_neg h21] at hval
      have := hmod_lt (i + wBase k (2 * k + 1 - t₂.val)); omega
    · rw [if_neg h10, if_neg h11, if_neg h20, if_pos h21] at hval
      have := hmod_lt (i + wBase k (2 * k + 1 - t₁.val)); omega
    · rw [if_neg h10, if_neg h11, if_neg h20, if_neg h21] at hval
      have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) hval
      have := wBase_inj (by omega) (by omega) heq
      exact Fin.ext (by omega)

/-- Backward Walecki path `P_0^-`:
`wBase k (2k - 1), wBase k (2k - 2), ..., wBase k 0, 2k`. -/
def pathZeroNegFn (k : ℕ) (t : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨if t.val = 2 * k then 2 * k else wBase k (2 * k - 1 - t.val),
   by
     split_ifs
     · omega
     · exact Nat.lt_trans (wBase_lt (by omega)) (by omega)⟩

lemma pathZeroNegFn_inj (k : ℕ) : Function.Injective (pathZeroNegFn k) := by
  intro t₁ t₂ h
  have hval : (pathZeroNegFn k t₁).val = (pathZeroNegFn k t₂).val := congrArg Fin.val h
  simp only [pathZeroNegFn] at hval
  split_ifs at hval with h1 h2 h3
  · exact Fin.ext (by omega)
  · have := wBase_lt (k := k) (s := 2 * k - 1 - t₂.val) (by omega); omega
  · have := wBase_lt (k := k) (s := 2 * k - 1 - t₁.val) (by omega); omega
  · have := wBase_inj (k := k) (by omega) (by omega) hval
    exact Fin.ext (by omega)

/-- Explicit path `P0` for `k ≥ 4`:
`0, 1, 2k, k, k-1, ..., 4, 2k-1, 3, 2, 2k-2, 2k-3, ..., k+1`. -/
def pathP0Val (k t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = 1 then 1
  else if t = 2 then 2 * k
  else if t < k then k + 3 - t
  else if t = k then 2 * k - 1
  else if t = k + 1 then 3
  else if t = k + 2 then 2
  else 3 * k + 1 - t

lemma pathP0Val_0 (k : ℕ) : pathP0Val k 0 = 0 := by simp [pathP0Val]
lemma pathP0Val_1 (k : ℕ) : pathP0Val k 1 = 1 := by simp [pathP0Val]
lemma pathP0Val_2 (k : ℕ) : pathP0Val k 2 = 2 * k := by simp [pathP0Val]
lemma pathP0Val_mid1 {k t : ℕ} (h1 : 3 ≤ t) (h2 : t < k) : pathP0Val k t = k + 3 - t := by
  unfold pathP0Val; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
lemma pathP0Val_k {k : ℕ} (hk : 4 ≤ k) : pathP0Val k k = 2 * k - 1 := by
  unfold pathP0Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP0Val_k1 {k : ℕ} (hk : 4 ≤ k) : pathP0Val k (k + 1) = 3 := by
  unfold pathP0Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
lemma pathP0Val_k2 {k : ℕ} (hk : 4 ≤ k) : pathP0Val k (k + 2) = 2 := by
  unfold pathP0Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP0Val_mid2 {k t : ℕ} (hk : 4 ≤ k) (h1 : k + 3 ≤ t) : pathP0Val k t = 3 * k + 1 - t := by
  unfold pathP0Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Inverse of `pathP0Val` on `0 .. 2k`. -/
def pathP0Inv (k v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v = 1 then 1
  else if v = 2 then k + 2
  else if v = 3 then k + 1
  else if v ≤ k then k + 3 - v
  else if v ≤ 2 * k - 2 then 3 * k + 1 - v
  else if v = 2 * k - 1 then k
  else 2

lemma pathP0Inv_left (k : ℕ) (hk : 4 ≤ k) {t : ℕ} (ht : t < 2 * k + 1) :
    pathP0Inv k (pathP0Val k t) = t := by
  by_cases h0 : t = 0
  · subst h0; rw [pathP0Val_0]; simp [pathP0Inv]
  · by_cases h1 : t = 1
    · subst h1; rw [pathP0Val_1]; simp [pathP0Inv]
    · by_cases h2 : t = 2
      · subst h2; rw [pathP0Val_2]; unfold pathP0Inv
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · by_cases h3 : t < k
        · rw [pathP0Val_mid1 (by omega) h3]; unfold pathP0Inv
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos (by omega)]; omega
        · by_cases h4 : t = k
          · subst h4; rw [pathP0Val_k hk]; unfold pathP0Inv
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_pos rfl]
          · by_cases h5 : t = k + 1
            · subst h5; rw [pathP0Val_k1 hk]; unfold pathP0Inv
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
            · by_cases h6 : t = k + 2
              · subst h6; rw [pathP0Val_k2 hk]; unfold pathP0Inv
                rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
              · rw [pathP0Val_mid2 hk (by omega)]; unfold pathP0Inv
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_pos (by omega)]; omega

def pathP0Fn (k : ℕ) (hk : 4 ≤ k) (t : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨pathP0Val k t.val, by unfold pathP0Val; split_ifs <;> omega⟩

lemma pathP0Fn_inj (k : ℕ) (hk : 4 ≤ k) : Function.Injective (pathP0Fn k hk) := by
  intro t₁ t₂ h
  have hval : pathP0Val k t₁.val = pathP0Val k t₂.val := congrArg Fin.val h
  have := congrArg (pathP0Inv k) hval
  rw [pathP0Inv_left k hk t₁.isLt, pathP0Inv_left k hk t₂.isLt] at this
  exact Fin.ext this

/-- Explicit path `P1` for `k ≥ 4`:
`1, 2k-1, wBase k 4, ..., wBase k (2k-1), 2k, 0, 2`. -/
def pathP1Val (k t : ℕ) : ℕ :=
  if t = 0 then 1
  else if t = 1 then 2 * k - 1
  else if t + 2 < 2 * k then wBase k (t + 2)
  else if t = 2 * k - 2 then 2 * k
  else if t = 2 * k - 1 then 0
  else 2

lemma pathP1Val_0 (k : ℕ) : pathP1Val k 0 = 1 := by simp [pathP1Val]
lemma pathP1Val_1 (k : ℕ) : pathP1Val k 1 = 2 * k - 1 := by simp [pathP1Val]
lemma pathP1Val_mid {k t : ℕ} (h1 : 2 ≤ t) (h2 : t + 2 < 2 * k) :
    pathP1Val k t = wBase k (t + 2) := by
  unfold pathP1Val; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
lemma pathP1Val_2k2 {k : ℕ} (hk : 4 ≤ k) : pathP1Val k (2 * k - 2) = 2 * k := by
  unfold pathP1Val; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP1Val_2k1 {k : ℕ} (hk : 4 ≤ k) : pathP1Val k (2 * k - 1) = 0 := by
  unfold pathP1Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP1Val_2k {k : ℕ} (hk : 4 ≤ k) : pathP1Val k (2 * k) = 2 := by
  unfold pathP1Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

def pathP1Fn (k : ℕ) (hk : 4 ≤ k) (t : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨pathP1Val k t.val, by
    unfold pathP1Val
    split_ifs
    · omega
    · omega
    · exact Nat.lt_trans (wBase_lt (by omega)) (by omega)
    · omega
    · omega
    · omega⟩

lemma wBase_ne_small {k s : ℕ} (hk : 4 ≤ k) (hs1 : 4 ≤ s) (hs2 : s < 2 * k) :
    wBase k s ≠ 0 ∧ wBase k s ≠ 1 ∧ wBase k s ≠ 2 ∧ wBase k s ≠ 2 * k - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [← wBase_zero k] at h; have := wBase_inj hs2 (by omega) h; omega
  · intro h; rw [← wBase_one k] at h; have := wBase_inj hs2 (by omega) h; omega
  · intro h; rw [← wBase_three k] at h; have := wBase_inj hs2 (by omega) h; omega
  · intro h; rw [← wBase_two k] at h; have := wBase_inj hs2 (by omega) h; omega

lemma pathP1Val_eq_wBase_iff {k t₁ t₂ : ℕ} (hk : 4 ≤ k)
    (ht1 : t₁ < 2 * k + 1) (ht2 : 2 ≤ t₂) (ht2' : t₂ + 2 < 2 * k)
    (h : pathP1Val k t₁ = wBase k (t₂ + 2)) : t₁ = t₂ := by
  have hlt := wBase_lt (k := k) (s := t₂ + 2) ht2'
  have hne := wBase_ne_small hk (s := t₂ + 2) (by omega) ht2'
  unfold pathP1Val at h
  split_ifs at h
  · omega
  · omega
  · have := wBase_inj (by omega) ht2' h; omega
  · omega
  · omega
  · omega

lemma pathP1Fn_inj (k : ℕ) (hk : 4 ≤ k) : Function.Injective (pathP1Fn k hk) := by
  intro t₁ t₂ h
  have hval : pathP1Val k t₁.val = pathP1Val k t₂.val := congrArg Fin.val h
  by_cases h2 : 2 ≤ t₂.val ∧ t₂.val + 2 < 2 * k
  · rw [pathP1Val_mid h2.1 h2.2] at hval
    exact Fin.ext (pathP1Val_eq_wBase_iff hk t₁.isLt h2.1 h2.2 hval)
  · by_cases h1 : 2 ≤ t₁.val ∧ t₁.val + 2 < 2 * k
    · rw [pathP1Val_mid h1.1 h1.2] at hval
      exact Fin.ext (pathP1Val_eq_wBase_iff hk t₂.isLt h1.1 h1.2 hval.symm).symm
    · have ht1 := t₁.isLt; have ht2 := t₂.isLt
      have hc1 : t₁.val = 0 ∨ t₁.val = 1 ∨ t₁.val = 2 * k - 2 ∨ t₁.val = 2 * k - 1 ∨ t₁.val = 2 * k := by omega
      have hc2 : t₂.val = 0 ∨ t₂.val = 1 ∨ t₂.val = 2 * k - 2 ∨ t₂.val = 2 * k - 1 ∨ t₂.val = 2 * k := by omega
      rcases hc1 with h1' | h1' | h1' | h1' | h1' <;>
        rw [h1'] at hval <;>
        rcases hc2 with h2' | h2' | h2' | h2' | h2' <;>
        rw [h2'] at hval <;>
        (try simp only [pathP1Val_0, pathP1Val_1, pathP1Val_2k2 hk, pathP1Val_2k1 hk, pathP1Val_2k hk] at hval) <;>
        exact Fin.ext (by omega)

/-- Explicit path `P2` for `k ≥ 4`:
`2k, (1 + wBase k (2k - 1)) % 2k, ..., (1 + wBase k 5) % 2k, 3, 0, 2k - 1, 2, 1`. -/
def pathP2Val (k t : ℕ) : ℕ :=
  if t = 0 then 2 * k
  else if t + 4 < 2 * k then (1 + wBase k (2 * k - t)) % (2 * k)
  else if t = 2 * k - 4 then 3
  else if t = 2 * k - 3 then 0
  else if t = 2 * k - 2 then 2 * k - 1
  else if t = 2 * k - 1 then 2
  else 1

lemma pathP2Val_0 (k : ℕ) : pathP2Val k 0 = 2 * k := by simp [pathP2Val]
lemma pathP2Val_mid {k t : ℕ} (h1 : 1 ≤ t) (h2 : t + 4 < 2 * k) :
    pathP2Val k t = (1 + wBase k (2 * k - t)) % (2 * k) := by
  unfold pathP2Val; rw [if_neg (by omega), if_pos h2]
lemma pathP2Val_2k4 {k : ℕ} (hk : 4 ≤ k) : pathP2Val k (2 * k - 4) = 3 := by
  unfold pathP2Val; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP2Val_2k3 {k : ℕ} (hk : 4 ≤ k) : pathP2Val k (2 * k - 3) = 0 := by
  unfold pathP2Val; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP2Val_2k2 {k : ℕ} (hk : 4 ≤ k) : pathP2Val k (2 * k - 2) = 2 * k - 1 := by
  unfold pathP2Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
lemma pathP2Val_2k1 {k : ℕ} (hk : 4 ≤ k) : pathP2Val k (2 * k - 1) = 2 := by
  unfold pathP2Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
lemma pathP2Val_2k {k : ℕ} (hk : 4 ≤ k) : pathP2Val k (2 * k) = 1 := by
  unfold pathP2Val
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

def pathP2Fn (k : ℕ) (hk : 4 ≤ k) (t : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨pathP2Val k t.val, by
    unfold pathP2Val
    split_ifs
    · omega
    · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega⟩

lemma one_add_wBase_ne_small {k s : ℕ} (hk : 4 ≤ k) (hs1 : 5 ≤ s) (hs2 : s < 2 * k) :
    (1 + wBase k s) % (2 * k) ≠ 0 ∧
    (1 + wBase k s) % (2 * k) ≠ 1 ∧
    (1 + wBase k s) % (2 * k) ≠ 2 ∧
    (1 + wBase k s) % (2 * k) ≠ 3 ∧
    (1 + wBase k s) % (2 * k) ≠ 2 * k - 1 := by
  have hw := wBase_lt (k := k) hs2
  have hmod : (1 + wBase k s) % (2 * k) = if 1 + wBase k s < 2 * k then 1 + wBase k s else 0 := by
    rw [mod_of_lt_two_mul (by omega)]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [hmod] at h; split_ifs at h
    · omega
    · have : wBase k s = 2 * k - 1 := by omega
      rw [← wBase_two k] at this; have := wBase_inj hs2 (by omega) this; omega
  · intro h; rw [hmod] at h; split_ifs at h
    · have : wBase k s = 0 := by omega
      rw [← wBase_zero k] at this; have := wBase_inj hs2 (by omega) this; omega
  · intro h; rw [hmod] at h; split_ifs at h
    · have : wBase k s = 1 := by omega
      rw [← wBase_one k] at this; have := wBase_inj hs2 (by omega) this; omega
  · intro h; rw [hmod] at h; split_ifs at h
    · have : wBase k s = 2 := by omega
      rw [← wBase_three k] at this; have := wBase_inj hs2 (by omega) this; omega
  · intro h; rw [hmod] at h; split_ifs at h
    · have : wBase k s = 2 * k - 2 := by omega
      rw [← wBase_four k] at this; have := wBase_inj hs2 (by omega) this; omega
    · omega

lemma pathP2Val_eq_wBase_iff {k t₁ t₂ : ℕ} (hk : 4 ≤ k)
    (ht1 : t₁ < 2 * k + 1) (ht2 : 1 ≤ t₂) (ht2' : t₂ + 4 < 2 * k)
    (h : pathP2Val k t₁ = (1 + wBase k (2 * k - t₂)) % (2 * k)) : t₁ = t₂ := by
  have hlt := Nat.mod_lt (1 + wBase k (2 * k - t₂)) (by omega : 0 < 2 * k)
  have hne := one_add_wBase_ne_small hk (s := 2 * k - t₂) (by omega) (by omega)
  unfold pathP2Val at h
  split_ifs at h
  · omega
  · have heq := mod_add_cancel_left (wBase_lt (by omega)) (wBase_lt (by omega)) h
    have := wBase_inj (by omega) (by omega) heq; omega
  all_goals omega

lemma pathP2Fn_inj (k : ℕ) (hk : 4 ≤ k) : Function.Injective (pathP2Fn k hk) := by
  intro t₁ t₂ h
  have hval : pathP2Val k t₁.val = pathP2Val k t₂.val := congrArg Fin.val h
  by_cases h2 : 1 ≤ t₂.val ∧ t₂.val + 4 < 2 * k
  · rw [pathP2Val_mid h2.1 h2.2] at hval
    exact Fin.ext (pathP2Val_eq_wBase_iff hk t₁.isLt h2.1 h2.2 hval)
  · by_cases h1 : 1 ≤ t₁.val ∧ t₁.val + 4 < 2 * k
    · rw [pathP2Val_mid h1.1 h1.2] at hval
      exact Fin.ext (pathP2Val_eq_wBase_iff hk t₂.isLt h1.1 h1.2 hval.symm).symm
    · have ht1 := t₁.isLt; have ht2 := t₂.isLt
      have hc1 : t₁.val = 0 ∨ t₁.val = 2 * k - 4 ∨ t₁.val = 2 * k - 3 ∨
                 t₁.val = 2 * k - 2 ∨ t₁.val = 2 * k - 1 ∨ t₁.val = 2 * k := by omega
      have hc2 : t₂.val = 0 ∨ t₂.val = 2 * k - 4 ∨ t₂.val = 2 * k - 3 ∨
                 t₂.val = 2 * k - 2 ∨ t₂.val = 2 * k - 1 ∨ t₂.val = 2 * k := by omega
      rcases hc1 with h1' | h1' | h1' | h1' | h1' | h1' <;>
        rw [h1'] at hval <;>
        rcases hc2 with h2' | h2' | h2' | h2' | h2' | h2' <;>
        rw [h2'] at hval <;>
        (try simp only [pathP2Val_0, pathP2Val_2k4 hk, pathP2Val_2k3 hk, pathP2Val_2k2 hk,
                        pathP2Val_2k1 hk, pathP2Val_2k hk] at hval) <;>
        exact Fin.ext (by omega)

/-- The family of `2k + 1` directed Hamilton paths for odd `m = 2k + 1` (`k ≥ 4`). -/
noncomputable def oddPaths (k : ℕ) (hk : 4 ≤ k) (idx : Fin (2 * k + 1)) :
    Equiv.Perm (Fin (2 * k + 1)) :=
  if idx.val = 0 then permOfInj (pathP0Fn k hk) (pathP0Fn_inj k hk)
  else if idx.val < k then permOfInj (pathPosFn k (by omega) idx.val) (pathPosFn_inj k (by omega) idx.val)
  else if idx.val = k then permOfInj (pathZeroNegFn k) (pathZeroNegFn_inj k)
  else if idx.val = k + 1 then permOfInj (pathP1Fn k hk) (pathP1Fn_inj k hk)
  else if idx.val < 2 * k then
    permOfInj (pathNegFn k (by omega) (idx.val - k)) (pathNegFn_inj k (by omega) (idx.val - k))
  else permOfInj (pathP2Fn k hk) (pathP2Fn_inj k hk)

/-- Helper to witness coverage by `P0`. -/
lemma cover_by_P0 {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (t : ℕ) (ht : t + 1 < 2 * k + 1)
    (hx : pathP0Val k t = x.val) (hy : pathP0Val k (t + 1) = y.val) :
    ∃ idx : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk idx ⟨r, by omega⟩ = x ∧ oddPaths k hk idx ⟨r + 1, hr⟩ = y :=
  ⟨⟨0, by omega⟩, t, ht,
    by apply Fin.ext; simp [oddPaths, permOfInj_apply, pathP0Fn, hx],
    by apply Fin.ext; simp [oddPaths, permOfInj_apply, pathP0Fn, hy]⟩

/-- Helper to witness coverage by `P1`. -/
lemma cover_by_P1 {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (t : ℕ) (ht : t + 1 < 2 * k + 1)
    (hx : pathP1Val k t = x.val) (hy : pathP1Val k (t + 1) = y.val) :
    ∃ idx : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk idx ⟨r, by omega⟩ = x ∧ oddPaths k hk idx ⟨r + 1, hr⟩ = y := by
  refine ⟨⟨k + 1, by omega⟩, t, ht, ?_, ?_⟩
  · apply Fin.ext
    have h1 : k + 1 ≠ 0 := by omega
    have h2 : ¬ (k + 1 < k) := by omega
    have h3 : k + 1 ≠ k := by omega
    simp [oddPaths, h1, h2, h3, permOfInj_apply, pathP1Fn, hx]
  · apply Fin.ext
    have h1 : k + 1 ≠ 0 := by omega
    have h2 : ¬ (k + 1 < k) := by omega
    have h3 : k + 1 ≠ k := by omega
    simp [oddPaths, h1, h2, h3, permOfInj_apply, pathP1Fn, hy]

/-- Helper to witness coverage by `P2`. -/
lemma cover_by_P2 {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (t : ℕ) (ht : t + 1 < 2 * k + 1)
    (hx : pathP2Val k t = x.val) (hy : pathP2Val k (t + 1) = y.val) :
    ∃ idx : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk idx ⟨r, by omega⟩ = x ∧ oddPaths k hk idx ⟨r + 1, hr⟩ = y := by
  refine ⟨⟨2 * k, by omega⟩, t, ht, ?_, ?_⟩
  · apply Fin.ext
    have h1 : 2 * k ≠ 0 := by omega
    have h2 : ¬ (2 * k < k) := by omega
    have h3 : 2 * k ≠ k := by omega
    have h4 : 2 * k ≠ k + 1 := by omega
    have h5 : ¬ (2 * k < 2 * k) := by omega
    simp [oddPaths, h1, h2, h3, h4, h5, permOfInj_apply, pathP2Fn, hx]
  · apply Fin.ext
    have h1 : 2 * k ≠ 0 := by omega
    have h2 : ¬ (2 * k < k) := by omega
    have h3 : 2 * k ≠ k := by omega
    have h4 : 2 * k ≠ k + 1 := by omega
    have h5 : ¬ (2 * k < 2 * k) := by omega
    simp [oddPaths, h1, h2, h3, h4, h5, permOfInj_apply, pathP2Fn, hy]

/-- Helper to witness coverage by `P_i^+` (`1 ≤ i < k`). -/
lemma cover_by_Pos {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < k)
    (t : ℕ) (ht : t + 1 < 2 * k + 1)
    (hx : (pathPosFn k (by omega) i ⟨t, by omega⟩).val = x.val)
    (hy : (pathPosFn k (by omega) i ⟨t + 1, ht⟩).val = y.val) :
    ∃ idx : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk idx ⟨r, by omega⟩ = x ∧ oddPaths k hk idx ⟨r + 1, hr⟩ = y := by
  refine ⟨⟨i, by omega⟩, t, ht, ?_, ?_⟩
  · apply Fin.ext
    have h0 : i ≠ 0 := by omega
    simp [oddPaths, h0, hi2, permOfInj_apply, hx]
  · apply Fin.ext
    have h0 : i ≠ 0 := by omega
    simp [oddPaths, h0, hi2, permOfInj_apply, hy]

/-- Helper to witness coverage by `P_i^-` (`2 ≤ i < k`). -/
lemma cover_by_Neg {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i < k)
    (t : ℕ) (ht : t + 1 < 2 * k + 1)
    (hx : (pathNegFn k (by omega) i ⟨t, by omega⟩).val = x.val)
    (hy : (pathNegFn k (by omega) i ⟨t + 1, ht⟩).val = y.val) :
    ∃ idx : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk idx ⟨r, by omega⟩ = x ∧ oddPaths k hk idx ⟨r + 1, hr⟩ = y := by
  refine ⟨⟨k + i, by omega⟩, t, ht, ?_, ?_⟩
  · apply Fin.ext
    have h0 : k + i ≠ 0 := by omega
    have h1 : ¬ (k + i < k) := by omega
    have h2 : k + i ≠ k := by omega
    have h3 : k + i ≠ k + 1 := by omega
    have h4 : k + i < 2 * k := by omega
    have h5 : k + i - k = i := by omega
    simp [oddPaths, h0, h1, h2, h3, h4, h5, permOfInj_apply, hx]
  · apply Fin.ext
    have h0 : k + i ≠ 0 := by omega
    have h1 : ¬ (k + i < k) := by omega
    have h2 : k + i ≠ k := by omega
    have h3 : k + i ≠ k + 1 := by omega
    have h4 : k + i < 2 * k := by omega
    have h5 : k + i - k = i := by omega
    simp [oddPaths, h0, h1, h2, h3, h4, h5, permOfInj_apply, hy]

/-- Helper to witness coverage by `P_0^-`. -/
lemma cover_by_ZeroNeg {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (t : ℕ) (ht : t + 1 < 2 * k + 1)
    (hx : (pathZeroNegFn k ⟨t, by omega⟩).val = x.val)
    (hy : (pathZeroNegFn k ⟨t + 1, ht⟩).val = y.val) :
    ∃ idx : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk idx ⟨r, by omega⟩ = x ∧ oddPaths k hk idx ⟨r + 1, hr⟩ = y := by
  refine ⟨⟨k, by omega⟩, t, ht, ?_, ?_⟩
  · apply Fin.ext
    have h0 : k ≠ 0 := by omega
    have h1 : ¬ (k < k) := by omega
    simp [oddPaths, h0, h1, permOfInj_apply, hx]
  · apply Fin.ext
    have h0 : k ≠ 0 := by omega
    have h1 : ¬ (k < k) := by omega
    simp [oddPaths, h0, h1, permOfInj_apply, hy]

/-- Coverage of edges `∞ → y` (`y < 2k`). -/
lemma tillson_odd_from_inf {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (hxinf : x.val = 2 * k) (hy : y.val < 2 * k) :
    ∃ i : Fin (2 * k + 1), ∃ s : ℕ, ∃ hs : s + 1 < 2 * k + 1,
      oddPaths k hk i ⟨s, by omega⟩ = x ∧ oddPaths k hk i ⟨s + 1, hs⟩ = y := by
  by_cases hy0 : y.val = 0
  · exact cover_by_P1 hk (2 * k - 2) (by omega)
      (by rw [pathP1Val_2k2 hk, hxinf])
      (by rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, pathP1Val_2k1 hk, hy0])
  · by_cases hyk : y.val < k
    · exact cover_by_Pos hk y.val (by omega) hyk 1 (by omega)
        (by simp [pathPosFn, hxinf])
        (by simp [pathPosFn, wBase_zero, Nat.mod_eq_of_lt (by omega : y.val < 2 * k)])
    · by_cases hyk0 : y.val = k
      · exact cover_by_P0 hk 2 (by omega)
          (by rw [pathP0Val_2, hxinf])
          (by rw [pathP0Val_mid1 (by omega) (by omega)]; omega)
      · by_cases hyk1 : y.val = k + 1
        · exact cover_by_P2 hk 0 (by omega)
            (by rw [pathP2Val_0, hxinf])
            (by rw [pathP2Val_mid (by omega) (by omega), wBase_last (by omega),
                    Nat.mod_eq_of_lt (by omega)]; omega)
        · exact cover_by_Neg hk (y.val - k) (by omega) (by omega) 1 (by omega)
            (by simp [pathNegFn, hxinf])
            (by simp only [pathNegFn]
                rw [if_neg (by omega), if_neg (by omega), show 2 * k + 1 - (1 + 1) = 2 * k - 1 by omega,
                    wBase_last (by omega), show y.val - k + k = y.val by omega, Nat.mod_eq_of_lt hy])

/-- Coverage of edges `x → ∞` (`x < 2k`). -/
lemma tillson_odd_to_inf {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    (hx : x.val < 2 * k) (hyinf : y.val = 2 * k) :
    ∃ i : Fin (2 * k + 1), ∃ s : ℕ, ∃ hs : s + 1 < 2 * k + 1,
      oddPaths k hk i ⟨s, by omega⟩ = x ∧ oddPaths k hk i ⟨s + 1, hs⟩ = y := by
  by_cases hx0 : x.val = 0
  · exact cover_by_ZeroNeg hk (2 * k - 1) (by omega)
      (by simp [pathZeroNegFn, show 2 * k - 1 ≠ 2 * k by omega, wBase_zero, hx0])
      (by simp [pathZeroNegFn, show 2 * k - 1 + 1 = 2 * k by omega, hyinf])
  · by_cases hx1 : x.val = 1
    · exact cover_by_P0 hk 1 (by omega)
        (by rw [pathP0Val_1, hx1])
        (by rw [pathP0Val_2, hyinf])
    · by_cases hxk : x.val < k
      · exact cover_by_Neg hk x.val (by omega) hxk 0 (by omega)
          (by simp [pathNegFn, Nat.mod_eq_of_lt hx])
          (by simp [pathNegFn, hyinf])
      · by_cases hxk0 : x.val = k
        · exact cover_by_P1 hk (2 * k - 3) (by omega)
            (by rw [pathP1Val_mid (by omega) (by omega),
                    show 2 * k - 3 + 2 = 2 * k - 1 by omega, wBase_last (by omega), hxk0])
            (by rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega, pathP1Val_2k2 hk, hyinf])
        · exact cover_by_Pos hk (x.val - k) (by omega) (by omega) 0 (by omega)
            (by simp [pathPosFn, show x.val - k + k = x.val by omega, Nat.mod_eq_of_lt hx])
            (by simp [pathPosFn, hyinf])

/-- Coverage of interior edges from `C_0^+`. -/
lemma tillson_odd_C0pos {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    {s : ℕ} (hs : s + 1 < 2 * k) (hxs : wBase k s = x.val) (hys : wBase k (s + 1) = y.val) :
    ∃ i : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk i ⟨r, by omega⟩ = x ∧ oddPaths k hk i ⟨r + 1, hr⟩ = y := by
  by_cases hs0 : s = 0
  · subst hs0; rw [wBase_zero] at hxs; rw [wBase_one] at hys
    exact cover_by_P0 hk 0 (by omega)
      (by rw [pathP0Val_0]; omega)
      (by rw [pathP0Val_1]; omega)
  · by_cases hs1 : s = 1
    · subst hs1; rw [wBase_one] at hxs; rw [wBase_two] at hys
      exact cover_by_P1 hk 0 (by omega)
        (by rw [pathP1Val_0]; omega)
        (by rw [pathP1Val_1]; omega)
    · by_cases hs2 : s = 2
      · subst hs2; rw [wBase_two] at hxs; rw [wBase_three] at hys
        exact cover_by_P2 hk (2 * k - 2) (by omega)
          (by rw [pathP2Val_2k2 hk]; omega)
          (by rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, pathP2Val_2k1 hk]; omega)
      · by_cases hs3 : s = 3
        · subst hs3; rw [wBase_three] at hxs; rw [wBase_four] at hys
          exact cover_by_P0 hk (k + 2) (by omega)
            (by rw [pathP0Val_k2 hk]; omega)
            (by rw [pathP0Val_mid2 hk (by omega)]; omega)
        · exact cover_by_P1 hk (s - 2) (by omega)
            (by rw [pathP1Val_mid (by omega) (by omega), show s - 2 + 2 = s by omega, hxs])
            (by rw [pathP1Val_mid (by omega) (by omega), show s - 2 + 1 + 2 = s + 1 by omega, hys])

/-- Coverage of interior edges from `C_1^-`. -/
lemma tillson_odd_C1neg {k : ℕ} (hk : 4 ≤ k) {x y : Fin (2 * k + 1)}
    {s : ℕ} (hs : s + 1 < 2 * k)
    (hxs : (1 + wBase k (s + 1)) % (2 * k) = x.val)
    (hys : (1 + wBase k s) % (2 * k) = y.val) :
    ∃ i : Fin (2 * k + 1), ∃ r : ℕ, ∃ hr : r + 1 < 2 * k + 1,
      oddPaths k hk i ⟨r, by omega⟩ = x ∧ oddPaths k hk i ⟨r + 1, hr⟩ = y := by
  by_cases hs0 : s = 0
  · subst hs0; rw [wBase_one] at hxs; rw [wBase_zero] at hys
    rw [Nat.mod_eq_of_lt (by omega)] at hxs hys
    exact cover_by_P2 hk (2 * k - 1) (by omega)
      (by rw [pathP2Val_2k1 hk]; omega)
      (by rw [show 2 * k - 1 + 1 = 2 * k by omega, pathP2Val_2k hk]; omega)
  · by_cases hs1 : s = 1
    · subst hs1; rw [wBase_two] at hxs; rw [wBase_one] at hys
      rw [show 1 + (2 * k - 1) = 2 * k by omega, Nat.mod_self] at hxs
      rw [Nat.mod_eq_of_lt (by omega)] at hys
      exact cover_by_P1 hk (2 * k - 1) (by omega)
        (by rw [pathP1Val_2k1 hk]; omega)
        (by rw [show 2 * k - 1 + 1 = 2 * k by omega, pathP1Val_2k hk]; omega)
    · by_cases hs2 : s = 2
      · subst hs2; rw [wBase_three] at hxs; rw [wBase_two] at hys
        rw [Nat.mod_eq_of_lt (by omega)] at hxs
        rw [show 1 + (2 * k - 1) = 2 * k by omega, Nat.mod_self] at hys
        exact cover_by_P2 hk (2 * k - 4) (by omega)
          (by rw [pathP2Val_2k4 hk]; omega)
          (by rw [show 2 * k - 4 + 1 = 2 * k - 3 by omega, pathP2Val_2k3 hk]; omega)
      · by_cases hs3 : s = 3
        · subst hs3; rw [wBase_four] at hxs; rw [wBase_three] at hys
          rw [Nat.mod_eq_of_lt (by omega)] at hxs hys
          exact cover_by_P0 hk k (by omega)
            (by rw [pathP0Val_k hk]; omega)
            (by rw [pathP0Val_k1 hk]; omega)
        · by_cases hs4 : s = 4
          · subst hs4; rw [wBase_five] at hxs; rw [wBase_four] at hys
            rw [Nat.mod_eq_of_lt (by omega)] at hxs hys
            exact cover_by_P0 hk (k - 1) (by omega)
              (by rw [pathP0Val_mid1 (by omega) (by omega)]; omega)
              (by rw [show k - 1 + 1 = k by omega, pathP0Val_k hk]; omega)
          · exact cover_by_P2 hk (2 * k - 1 - s) (by omega)
              (by rw [pathP2Val_mid (by omega) (by omega),
                      show 2 * k - (2 * k - 1 - s) = s + 1 by omega, hxs])
              (by rw [pathP2Val_mid (by omega) (by omega),
                      show 2 * k - (2 * k - 1 - s + 1) = s by omega, hys])

/-- Odd case: for every `k ≥ 4`, `K_{2k+1}^*` is covered by `2k + 1` directed Hamilton paths. -/
lemma tillson_odd (k : ℕ) (hk : 4 ≤ k) :
    ∃ p : Fin (2 * k + 1) → Equiv.Perm (Fin (2 * k + 1)),
      ∀ x y : Fin (2 * k + 1), x ≠ y →
        ∃ i : Fin (2 * k + 1), ∃ s : ℕ, ∃ hs : s + 1 < 2 * k + 1,
          p i ⟨s, by omega⟩ = x ∧ p i ⟨s + 1, hs⟩ = y := by
  refine ⟨oddPaths k hk, ?_⟩
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  by_cases hxinf : x.val = 2 * k
  · exact tillson_odd_from_inf hk hxinf (by omega)
  · by_cases hyinf : y.val = 2 * k
    · exact tillson_odd_to_inf hk (by omega) hyinf
    · have hx : x.val < 2 * k := by omega
      have hy : y.val < 2 * k := by omega
      rcases walecki_pair_cover (by omega) x.val y.val hx hy hne with
        ⟨i, hik, s, hs, hxs, hys⟩ | ⟨i, hik, s, hs, hxs, hys⟩
      · -- Edge in `C_i^+` (`0 ≤ i < k`):
        by_cases hi0 : i = 0
        · subst hi0
          simp only [zero_add, Nat.mod_eq_of_lt (wBase_lt (by omega : s < 2 * k)),
                     Nat.mod_eq_of_lt (wBase_lt hs)] at hxs hys
          exact tillson_odd_C0pos hk hs hxs hys
        · by_cases hslast : s = 2 * k - 2
          · subst hslast
            rw [wBase_penult (by omega)] at hxs
            rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, wBase_last (by omega)] at hys
            rw [Nat.mod_eq_of_lt (by omega : i + k < 2 * k)] at hys
            by_cases hik1 : i = k - 1
            · rw [show i + (k + 1) = 2 * k by omega, Nat.mod_self] at hxs
              exact cover_by_P2 hk (2 * k - 3) (by omega)
                (by rw [pathP2Val_2k3 hk, hxs])
                (by rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega, pathP2Val_2k2 hk]; omega)
            · rw [Nat.mod_eq_of_lt (by omega : i + (k + 1) < 2 * k)] at hxs
              by_cases hik2 : i = k - 2
              · exact cover_by_P1 hk 1 (by omega)
                  (by rw [pathP1Val_1]; omega)
                  (by rw [pathP1Val_mid (by omega) (by omega), show 1 + 1 + 2 = 4 by omega,
                          wBase_four]; omega)
              · exact cover_by_P0 hk (2 * k - i) (by omega)
                  (by rw [pathP0Val_mid2 hk (by omega)]; omega)
                  (by rw [pathP0Val_mid2 hk (by omega)]; omega)
          · exact cover_by_Pos hk i (by omega) hik (s + 2) (by omega)
              (by simp [pathPosFn, show s + 2 ≠ 0 by omega, show s + 2 ≠ 1 by omega, hxs])
              (by simp [pathPosFn, show s + 2 + 1 ≠ 0 by omega, show s + 2 + 1 ≠ 1 by omega,
                        show s + 2 + 1 - 2 = s + 1 by omega, hys])
      · -- Edge in `C_i^-` (`0 ≤ i < k`):
        by_cases hi0 : i = 0
        · subst hi0
          simp only [zero_add, Nat.mod_eq_of_lt (wBase_lt hs),
                     Nat.mod_eq_of_lt (wBase_lt (by omega : s < 2 * k))] at hxs hys
          exact cover_by_ZeroNeg hk (2 * k - 2 - s) (by omega)
            (by simp [pathZeroNegFn, show 2 * k - 2 - s ≠ 2 * k by omega,
                      show 2 * k - 1 - (2 * k - 2 - s) = s + 1 by omega, hxs])
            (by simp [pathZeroNegFn, show 2 * k - 2 - s + 1 ≠ 2 * k by omega,
                      show 2 * k - 1 - (2 * k - 2 - s + 1) = s by omega, hys])
        · by_cases hi1 : i = 1
          · subst hi1
            exact tillson_odd_C1neg hk hs hxs hys
          · by_cases hs0 : s = 0
            · subst hs0; rw [wBase_one] at hxs; rw [wBase_zero] at hys
              rw [Nat.mod_eq_of_lt (by omega : i + 1 < 2 * k)] at hxs
              rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : i < 2 * k)] at hys
              by_cases hi2 : i = 2
              · exact cover_by_P0 hk (k + 1) (by omega)
                  (by rw [pathP0Val_k1 hk]; omega)
                  (by rw [pathP0Val_k2 hk]; omega)
              · by_cases hi3 : i = 3
                · exact cover_by_P2 hk (2 * k - 5) (by omega)
                    (by rw [pathP2Val_mid (by omega) (by omega),
                            show 2 * k - (2 * k - 5) = 5 by omega, wBase_five,
                            Nat.mod_eq_of_lt (by omega)]; omega)
                    (by rw [show 2 * k - 5 + 1 = 2 * k - 4 by omega, pathP2Val_2k4 hk]; omega)
                · exact cover_by_P0 hk (k + 2 - i) (by omega)
                    (by rw [pathP0Val_mid1 (by omega) (by omega)]; omega)
                    (by rw [pathP0Val_mid1 (by omega) (by omega)]; omega)
            · exact cover_by_Neg hk i (by omega) hik (2 * k - s) (by omega)
                (by simp [pathNegFn, show 2 * k - s ≠ 0 by omega, show 2 * k - s ≠ 1 by omega,
                          show 2 * k + 1 - (2 * k - s) = s + 1 by omega, hxs])
                (by simp [pathNegFn, show 2 * k - s + 1 ≠ 0 by omega, show 2 * k - s + 1 ≠ 1 by omega,
                          show 2 * k + 1 - (2 * k - s + 1) = s by omega, hys])

end OddCase

/-- Tillson's decomposition of `K_m^*` into `m` directed Hamilton paths for all `m ≥ 8`. -/
theorem tillson_decomp : TillsonDecompStatement := by
  intro m hm
  by_cases heven : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    exact tillson_even k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    exact tillson_odd k (by omega)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Tillson
