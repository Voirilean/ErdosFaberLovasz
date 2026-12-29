import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PotentialHelpers

/-!
# Path absorption, cluster balancing, and connectivity via exponential potentials

Constructs the path-absorbing subdigraph `F_path ⊆ G` and balanced cluster subsets
`A i ⊆ V' i`, `B i ⊆ V' (σ i)` for `ConnectedFactorStatement`:
1. First adds `L - 1` balanced pairs of right-shifted walks connecting cluster `0` to
   every other cluster `i : Fin L`.
2. Then absorbs each vertex `x ∈ V_0 = V \ ⋃_i V' i` via a 2-arc path `u → x → w`
   (`u ∈ Avail a`, `w ∈ Avail b`) together with a short right-shifted balancing walk from
   `σ⁻¹ b` to `a` avoiding overused clusters `Bad_bal`.
3. Maintains exponential potentials `potA`, `potB` at every step (via Markov + `ε`-regularity
   for balancing edges and averaging for `u, w`), guaranteeing final minimum degrees
   `≥ (d_pair i / 4) |B i|` and `≥ (d_pair i / 4) |A i|` as well as
   `(ε_out, d_pair i)`-superregularity and `(2ε)`-regularity.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PathAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PotentialHelpers

/-- Bundled problem data and parameter hypotheses for `PathAbsorb`. -/
structure Ctx (V : Type) [Fintype V] [DecidableEq V] where
  α : ℝ
  ν : ℝ
  τ : ℝ
  d : ℝ
  ε : ℝ
  ε_out : ℝ
  n : ℕ
  L : ℕ
  m : ℕ
  m' : ℕ
  m0 : ℕ
  G : Finset (V × V)
  G' : Finset (V × V)
  P : EqualPartition V L m
  σ : Equiv.Perm (Fin L)
  V' : Fin L → Finset V
  d_pair : Fin L → ℝ
  hα0 : 0 < α
  hα1 : α < 1
  hν0 : 0 < ν
  hντ : ν ≤ τ
  h100τ : 100 * τ ≤ α
  hd0 : 0 < d
  hdα : d ≤ α / 100
  h20d : 20 * d ≤ ν
  hε0 : 0 < ε
  hε1 : ε < 1
  h200ε : 200 * ε ≤ ν ^ 2
  h100ε : 100 * ε ≤ d
  hεout0 : 0 < ε_out
  hεout1 : ε_out < 1
  h1e6 : 10 ^ 6 * ε ≤ ν ^ 2 * ε_out ^ 2
  hn : Fintype.card V = n
  hL2 : 2 ≤ L
  hm0 : 3 ≤ m0
  hm'_m0 : 2 * m0 ≤ m'
  hm'_exc : 1 ≤ (50 * ε / α) * (m' : ℝ)
  hm'_bal : 1 ≤ (2000 * ε / ν ^ 2) * (m' : ℝ)
  hm'_conn : (4 * L * (Nat.ceil (8 / ν) + 5) : ℝ) ≤ (1000 * ε / ν ^ 2) * (m' : ℝ)
  hm'_conn_tot : (4 * (Nat.ceil (8 / ν) + 5) : ℝ) ≤ (ε / ν) * (m : ℝ)
  hm'_pot : 100 / d ^ 2 ≤ (m' : ℝ)
  hGloopless : IsLooplessDigraph G
  hdegG : ∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧ α * (n : ℝ) ≤ (dIn G v : ℝ)
  hexc : (P.exc.card : ℝ) ≤ ε * (n : ℝ)
  hG'sub : G' ⊆ G
  hRexp : IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G')
  hRdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut (reducedHighGraph ε d P G') i : ℝ) ∧
                        (α / 2) * (L : ℝ) ≤ (dIn (reducedHighGraph ε d P G') i : ℝ)
  hσ_mem : ∀ i : Fin L, (i, σ i) ∈ reducedHighGraph ε d P G'
  hm'_lo : (1 - 5 * ε) * (m : ℝ) ≤ (m' : ℝ)
  hm'_hi : m' ≤ m
  hV'_sub : ∀ i : Fin L, V' i ⊆ P.cl i
  hV'_card : ∀ i : Fin L, (V' i).card = m'
  hd_bounds : ∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1
  hSR : ∀ i : Fin L, IsSuperregular (10 * ε) (d_pair i) G' (V' i) (V' (σ i))

namespace Ctx

variable {V : Type} [Fintype V] [DecidableEq V] (C : Ctx V)

noncomputable def R : Finset (Fin C.L × Fin C.L) := reducedHighGraph C.ε C.d C.P C.G'

def V0 : Finset V := Finset.univ \ (Finset.univ : Finset (Fin C.L)).biUnion C.V'

noncomputable def q_exc : ℕ := Nat.floor ((100 * C.ε / C.α) * (C.m' : ℝ))

noncomputable def q_bal : ℕ := Nat.floor ((4000 * C.ε / C.ν ^ 2) * (C.m' : ℝ))

noncomputable def K : ℕ := Nat.ceil (8 / C.ν) + 3

lemma hLpos : 0 < C.L := by have := C.hL2; omega
lemma hm'pos : 0 < C.m' := by have := C.hm0; have := C.hm'_m0; omega
lemma hmpos : 0 < C.m := lt_of_lt_of_le C.hm'pos C.hm'_hi
lemma hm'Rpos : (0 : ℝ) < (C.m' : ℝ) := Nat.cast_pos.mpr C.hm'pos
lemma hmRpos : (0 : ℝ) < (C.m : ℝ) := Nat.cast_pos.mpr C.hmpos

lemma hν_le_α : 100 * C.ν ≤ C.α := by linarith [C.hντ, C.h100τ]
lemma hν_lt_1 : C.ν < 1 := by linarith [C.hν_le_α, C.hα1]
lemma hε_le_1e2 : 100 * C.ε ≤ 1 := by linarith [C.h100ε, C.hdα, C.hα1]

lemma hV'_disj {i j : Fin C.L} (hij : i ≠ j) : Disjoint (C.V' i) (C.V' j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  have h1 := C.hV'_sub i hvi
  have h2 := C.hV'_sub j hvj
  simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [h1] at h2
  exact hij (Option.some.inj h2)

lemma hV0_disj (k : Fin C.L) : Disjoint C.V0 (C.V' k) := by
  rw [Finset.disjoint_left]
  intro v hv0 hvk
  simp only [V0, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists] at hv0
  exact hv0 k hvk

lemma mem_V0_or_V' (v : V) : v ∈ C.V0 ∨ ∃ k : Fin C.L, v ∈ C.V' k := by
  by_cases h : v ∈ (Finset.univ : Finset (Fin C.L)).biUnion C.V'
  · right
    rcases Finset.mem_biUnion.mp h with ⟨k, _, hvk⟩
    exact ⟨k, hvk⟩
  · left
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩

lemma V0_card_le : (C.V0.card : ℝ) ≤ 6 * C.ε * (C.n : ℝ) := by
  have hbi_card : ((Finset.univ : Finset (Fin C.L)).biUnion C.V').card = C.L * C.m' := by
    rw [Finset.card_biUnion]
    · simp [C.hV'_card]
    · intro i _ j _ hij
      exact C.hV'_disj hij
  have hpart : C.n = C.P.exc.card + C.L * C.m := by
    rw [← C.hn]
    exact partition_card_eq C.P
  have hV0_eq : C.V0.card + C.L * C.m' = C.n := by
    have hsub : (Finset.univ : Finset (Fin C.L)).biUnion C.V' ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, C.hn, hbi_card] at hs
    exact hs
  have hV0_eqR : (C.V0.card : ℝ) = (C.P.exc.card : ℝ) + (C.L : ℝ) * ((C.m : ℝ) - (C.m' : ℝ)) := by
    have h1 : (C.V0.card : ℝ) + (C.L : ℝ) * (C.m' : ℝ) = (C.n : ℝ) := by exact_mod_cast hV0_eq
    have h2 : (C.n : ℝ) = (C.P.exc.card : ℝ) + (C.L : ℝ) * (C.m : ℝ) := by exact_mod_cast hpart
    linarith
  have hLm_le_n : (C.L : ℝ) * (C.m : ℝ) ≤ (C.n : ℝ) := by
    have : C.L * C.m ≤ C.n := by omega
    exact_mod_cast this
  have hdiff : (C.m : ℝ) - (C.m' : ℝ) ≤ 5 * C.ε * (C.m : ℝ) := by linarith [C.hm'_lo]
  have hmul : (C.L : ℝ) * ((C.m : ℝ) - (C.m' : ℝ)) ≤ 5 * C.ε * ((C.L : ℝ) * (C.m : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg C.L)
    linarith
  have h5 : 5 * C.ε * ((C.L : ℝ) * (C.m : ℝ)) ≤ 5 * C.ε * (C.n : ℝ) :=
    mul_le_mul_of_nonneg_left hLm_le_n (by linarith [C.hε0])
  linarith [C.hexc]

lemma q_exc_le : (C.q_exc : ℝ) ≤ (100 * C.ε / C.α) * (C.m' : ℝ) :=
  Nat.floor_le (by have := C.hε0; have := C.hα0; positivity)

lemma q_exc_ge : (50 * C.ε / C.α) * (C.m' : ℝ) ≤ (C.q_exc : ℝ) := by
  unfold q_exc
  have h1 := Nat.sub_one_lt_floor ((100 * C.ε / C.α) * (C.m' : ℝ))
  have h2 := C.hm'_exc
  have h3 : (100 * C.ε / C.α) * (C.m' : ℝ) = 2 * ((50 * C.ε / C.α) * (C.m' : ℝ)) := by ring
  linarith

lemma q_bal_le : (C.q_bal : ℝ) ≤ (4000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) :=
  Nat.floor_le (by have := C.hε0; have := C.hν0; positivity)

lemma q_bal_ge : (2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) ≤ (C.q_bal : ℝ) := by
  unfold q_bal
  have h1 := Nat.sub_one_lt_floor ((4000 * C.ε / C.ν ^ 2) * (C.m' : ℝ))
  have h2 := C.hm'_bal
  have h3 : (4000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) = 2 * ((2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ)) := by ring
  linarith

lemma q_total_le : ((C.q_exc + C.q_bal : ℕ) : ℝ) ≤ (4001 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by
  push_cast
  have h1 : 100 * C.ε / C.α ≤ C.ε / C.ν ^ 2 := by
    have hαpos : 0 < C.α := C.hα0
    have hν2pos : 0 < C.ν ^ 2 := pow_pos C.hν0 2
    rw [div_le_div_iff₀ hαpos hν2pos]
    have hν2_le : 100 * C.ν ^ 2 ≤ C.α := by nlinarith [C.hν_le_α, C.hν_lt_1, C.hν0]
    nlinarith [C.hε0]
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt C.hm'Rpos)
  have h3 : (C.ε / C.ν ^ 2) * (C.m' : ℝ) + (4000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) =
      (4001 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by ring
  linarith [C.q_exc_le, C.q_bal_le]

lemma delta_le_epsout : (4001 * C.ε / C.ν ^ 2) ≤ C.ε_out / 100 := by
  have hν2pos : 0 < C.ν ^ 2 := pow_pos C.hν0 2
  rw [div_le_div_iff₀ hν2pos (by norm_num : (0 : ℝ) < 100)]
  have hεout2 : C.ε_out ^ 2 ≤ C.ε_out := by nlinarith [C.hεout0, C.hεout1]
  nlinarith [C.h1e6, hν2pos]

lemma half_m'_le_m : (C.m : ℝ) / 2 ≤ (C.m' : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ 1 - 5 * C.ε := by linarith [C.hε_le_1e2]
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt C.hmRpos)
  linarith [C.hm'_lo]

lemma q_total_le_eighth : ((C.q_exc + C.q_bal : ℕ) : ℝ) ≤ (C.m' : ℝ) / 8 := by
  have h1 := C.q_total_le
  have h2 := C.delta_le_epsout
  have h3 : (4001 * C.ε / C.ν ^ 2) ≤ 1 / 8 := by linarith [C.hεout1]
  have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt C.hm'Rpos)
  linarith

lemma deg_ub_out (k : Fin C.L) (a : V) (ha : a ∈ C.V' k) :
    (pairArcCard C.G' {a} (C.V' (C.σ k)) : ℝ) ≤ 2 * C.d_pair k * (C.m' : ℝ) := by
  have h := (C.hSR k).2.1 a ha
  rw [C.hV'_card (C.σ k), abs_le] at h
  have h10ε : 10 * C.ε ≤ C.d_pair k := by linarith [C.hε0, C.h100ε, (C.hd_bounds k).1]
  have h2 := mul_le_mul_of_nonneg_right h10ε (le_of_lt C.hm'Rpos)
  linarith

lemma deg_ub_in (k : Fin C.L) (b : V) (hb : b ∈ C.V' (C.σ k)) :
    (pairArcCard C.G' (C.V' k) {b} : ℝ) ≤ 2 * C.d_pair k * (C.m' : ℝ) := by
  have h := (C.hSR k).2.2 b hb
  rw [C.hV'_card k, abs_le] at h
  have h10ε : 10 * C.ε ≤ C.d_pair k := by linarith [C.hε0, C.h100ε, (C.hd_bounds k).1]
  have h2 := mul_le_mul_of_nonneg_right h10ε (le_of_lt C.hm'Rpos)
  linarith

lemma n_le_four_thirds_Lm' : (C.n : ℝ) ≤ (4 / 3 : ℝ) * (C.L : ℝ) * (C.m' : ℝ) := by
  have hpart : C.n = C.P.exc.card + C.L * C.m := by
    rw [← C.hn]; exact partition_card_eq C.P
  have hpartR : (C.n : ℝ) = (C.P.exc.card : ℝ) + (C.L : ℝ) * (C.m : ℝ) := by exact_mod_cast hpart
  have h1 : (1 - C.ε) * (C.n : ℝ) ≤ (C.L : ℝ) * (C.m : ℝ) := by linarith [C.hexc]
  have h2 : (1 - 5 * C.ε) * ((C.L : ℝ) * (C.m : ℝ)) ≤ (C.L : ℝ) * (C.m' : ℝ) := by
    have := mul_le_mul_of_nonneg_left C.hm'_lo (Nat.cast_nonneg C.L)
    linarith
  have h3 : (1 - 5 * C.ε) * ((1 - C.ε) * (C.n : ℝ)) ≤ (C.L : ℝ) * (C.m' : ℝ) := by
    have h15 : 0 ≤ 1 - 5 * C.ε := by linarith [C.hε_le_1e2]
    exact le_trans (mul_le_mul_of_nonneg_left h1 h15) h2
  have hprod : (3 / 4 : ℝ) ≤ (1 - 5 * C.ε) * (1 - C.ε) := by
    nlinarith [C.hε0, C.hε_le_1e2]
  have hn_nn : (0 : ℝ) ≤ (C.n : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma Lm'_le_n : (C.L : ℝ) * (C.m' : ℝ) ≤ (C.n : ℝ) := by
  have hpart : C.n = C.P.exc.card + C.L * C.m := by
    rw [← C.hn]; exact partition_card_eq C.P
  have hle : C.L * C.m' ≤ C.n := by
    have := Nat.mul_le_mul_left C.L C.hm'_hi
    omega
  exact_mod_cast hle

lemma K_le_twelve_div_ν : (C.K : ℝ) ≤ 12 / C.ν := by
  have h1 : (Nat.ceil (8 / C.ν) : ℝ) < 8 / C.ν + 1 := Nat.ceil_lt_add_one (by have := C.hν0; positivity)
  have hK : (C.K : ℝ) = (Nat.ceil (8 / C.ν) : ℝ) + 3 := by unfold Ctx.K; push_cast; ring
  have h4 : (4 : ℝ) ≤ 4 / C.ν := by
    rw [le_div_iff₀ C.hν0]; linarith [C.hν_lt_1]
  have hsum : 8 / C.ν + 4 / C.ν = 12 / C.ν := by ring
  linarith

end Ctx

/-- State of the iterative path-absorption and balancing construction. -/
structure State {V : Type} [Fintype V] [DecidableEq V] (C : Ctx V) where
  F : Finset (V × V)
  D : Fin C.L → Finset V
  D' : Fin C.L → Finset V
  abs : Finset V
  c_exc_out : Fin C.L → ℕ
  c_exc_in : Fin C.L → ℕ
  c_bal_out : Fin C.L → ℕ
  c_bal_in : Fin C.L → ℕ

namespace State

variable {V : Type} [Fintype V] [DecidableEq V] {C : Ctx V} (S : State C)

/-- Vertices of `V' k` still completely untouched by `S.F` (neither in `D k` nor in `D' (σ⁻¹ k)`). -/
def avail (k : Fin C.L) : Finset V :=
  C.V' k \ (S.D k ∪ S.D' (C.σ.symm k))

/-- Clusters that have reached the balancing quota `q_bal` on either side. -/
noncomputable def badBal : Finset (Fin C.L) :=
  Finset.univ.filter (fun k => C.q_bal ≤ S.c_bal_out k ∨ C.q_bal ≤ S.c_bal_in k)

/-- Core invariant preserved by every single-edge and single-absorption update (excluding balance). -/
structure CoreInv (S : State C) : Prop where
  hF_sub : S.F ⊆ C.G
  hF_loop : IsLooplessDigraph S.F
  hF_no_V0_V0 : ∀ u v : V, (u, v) ∈ S.F → u ∈ C.V0 → v ∉ C.V0
  habs_sub : S.abs ⊆ C.V0
  hD_sub : ∀ k : Fin C.L, S.D k ⊆ C.V' k
  hD'_sub : ∀ k : Fin C.L, S.D' k ⊆ C.V' (C.σ k)
  hDD'_disj : ∀ k : Fin C.L, Disjoint (S.D k) (S.D' (C.σ.symm k))
  hD_card : ∀ k : Fin C.L, (S.D k).card = S.c_exc_out k + S.c_bal_out k
  hD'_card : ∀ k : Fin C.L, (S.D' k).card = S.c_exc_in k + S.c_bal_in k
  h_exc_out_le : ∀ k : Fin C.L, S.c_exc_out k ≤ C.q_exc
  h_exc_in_le : ∀ k : Fin C.L, S.c_exc_in k ≤ C.q_exc
  h_bal_out_le : ∀ k : Fin C.L, S.c_bal_out k ≤ C.q_bal
  h_bal_in_le : ∀ k : Fin C.L, S.c_bal_in k ≤ C.q_bal
  hdeg_V0 : ∀ v ∈ C.V0,
    dOut S.F v = (if v ∈ S.abs then 1 else 0) ∧
    dIn S.F v = (if v ∈ S.abs then 1 else 0)
  hdeg_V' : ∀ (k : Fin C.L), ∀ v ∈ C.V' k,
    dOut S.F v = (if v ∈ S.D k then 1 else 0) ∧
    dIn S.F v = (if v ∈ S.D' (C.σ.symm k) then 1 else 0)
  hpotA : ∀ k : Fin C.L,
    potA C.G' (C.V' k) (S.D' k) ≤
      (C.m' : ℝ) * Real.exp ((8 * (S.c_exc_in k : ℝ) / C.α + 8 * (S.c_bal_in k : ℝ)) * C.d_pair k)
  hpotB : ∀ k : Fin C.L,
    potB C.G' (C.V' (C.σ k)) (S.D k) ≤
      (C.m' : ℝ) * Real.exp ((8 * (S.c_exc_out k : ℝ) / C.α + 8 * (S.c_bal_out k : ℝ)) * C.d_pair k)

/-- Balance condition: `|D k| = |D' k|` for every cluster `k`. -/
def Balanced (S : State C) : Prop :=
  ∀ k : Fin C.L, (S.D k).card = (S.D' k).card

/-- Empty initial state. -/
def init (C : Ctx V) : State C where
  F := ∅
  D := fun _ => ∅
  D' := fun _ => ∅
  abs := ∅
  c_exc_out := fun _ => 0
  c_exc_in := fun _ => 0
  c_bal_out := fun _ => 0
  c_bal_in := fun _ => 0

lemma init_coreInv (C : Ctx V) : (init C).CoreInv where
  hF_sub := Finset.empty_subset _
  hF_loop := fun _ h => absurd h (Finset.not_mem_empty _)
  hF_no_V0_V0 := fun _ _ h => absurd h (Finset.not_mem_empty _)
  habs_sub := Finset.empty_subset _
  hD_sub := fun _ => Finset.empty_subset _
  hD'_sub := fun _ => Finset.empty_subset _
  hDD'_disj := fun _ => Finset.disjoint_empty_left _
  hD_card := fun _ => rfl
  hD'_card := fun _ => rfl
  h_exc_out_le := fun _ => Nat.zero_le _
  h_exc_in_le := fun _ => Nat.zero_le _
  h_bal_out_le := fun _ => Nat.zero_le _
  h_bal_in_le := fun _ => Nat.zero_le _
  hdeg_V0 := fun _ _ => by simp [init, dOut, dIn]
  hdeg_V' := fun _ _ _ => by simp [init, dOut, dIn]
  hpotA := fun k => by simp [init, potA_empty, C.hV'_card]
  hpotB := fun k => by simp [init, potB_empty, C.hV'_card]

lemma init_balanced (C : Ctx V) : (init C).Balanced := fun _ => rfl

lemma avail_card_ge (hinv : S.CoreInv) (k : Fin C.L) :
    (C.m' : ℝ) / 2 ≤ ((S.avail k).card : ℝ) := by
  have hsub : S.D k ∪ S.D' (C.σ.symm k) ⊆ C.V' k :=
    Finset.union_subset (hinv.hD_sub k) (by simpa using hinv.hD'_sub (C.σ.symm k))
  have hs := Finset.card_sdiff_add_card_eq_card hsub
  have hu : (S.D k ∪ S.D' (C.σ.symm k)).card ≤ (S.D k).card + (S.D' (C.σ.symm k)).card :=
    Finset.card_union_le _ _
  have hD : (S.D k).card ≤ C.q_exc + C.q_bal := by
    rw [hinv.hD_card k]; exact Nat.add_le_add (hinv.h_exc_out_le k) (hinv.h_bal_out_le k)
  have hD' : (S.D' (C.σ.symm k)).card ≤ C.q_exc + C.q_bal := by
    rw [hinv.hD'_card (C.σ.symm k)]
    exact Nat.add_le_add (hinv.h_exc_in_le _) (hinv.h_bal_in_le _)
  have htot : ((S.D k ∪ S.D' (C.σ.symm k)).card : ℝ) ≤ 2 * ((C.q_exc + C.q_bal : ℕ) : ℝ) := by
    have : (S.D k ∪ S.D' (C.σ.symm k)).card ≤ 2 * (C.q_exc + C.q_bal) := by omega
    exact_mod_cast this
  have hsR : ((S.avail k).card : ℝ) + ((S.D k ∪ S.D' (C.σ.symm k)).card : ℝ) = (C.m' : ℝ) := by
    unfold avail
    rw [← C.hV'_card k]
    exact_mod_cast hs
  linarith [C.q_total_le_eighth]

lemma dOut_insert_arc (F : Finset (V × V)) (u v w : V) (hnot : (u, v) ∉ F) :
    dOut (insert (u, v) F) w = dOut F w + if w = u then 1 else 0 := by
  unfold dOut
  rw [Finset.filter_insert]
  by_cases hwu : w = u
  · subst hwu
    simp only [true_iff, ↓reduceIte]
    rw [Finset.card_insert_of_not_mem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
  · simp [Ne.symm hwu, hwu]

lemma dIn_insert_arc (F : Finset (V × V)) (u v w : V) (hnot : (u, v) ∉ F) :
    dIn (insert (u, v) F) w = dIn F w + if w = v then 1 else 0 := by
  unfold dIn
  rw [Finset.filter_insert]
  by_cases hwv : w = v
  · subst hwv
    simp only [true_iff, ↓reduceIte]
    rw [Finset.card_insert_of_not_mem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
  · simp [Ne.symm hwv, hwv]

lemma arc_not_mem_of_dOut_zero {F : Finset (V × V)} {u v : V} (h : dOut F u = 0) :
    (u, v) ∉ F := by
  intro hmem
  have hpos : 0 < dOut F u := Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  omega

/-- Add a single balancing edge `(u, v) ∈ G'` from `Avail c` to `Avail (σ k)` where `(c, σ k) ∈ R`,
via Markov half-sets and `ε`-regularity. -/
lemma add_balancing_edge (hinv : S.CoreInv) (c k : Fin C.L)
    (hR : (c, C.σ k) ∈ C.R)
    (hc_bal : S.c_bal_out c < C.q_bal)
    (hk_bal : S.c_bal_in k < C.q_bal) :
    ∃ (u v : V) (S' : State C),
      u ∈ S.avail c ∧ v ∈ S.avail (C.σ k) ∧ (u, v) ∈ C.G' ∧
      S'.F = insert (u, v) S.F ∧
      S'.D = Function.update S.D c (insert u (S.D c)) ∧
      S'.D' = Function.update S.D' k (insert v (S.D' k)) ∧
      S'.abs = S.abs ∧
      S'.c_exc_out = S.c_exc_out ∧
      S'.c_exc_in = S.c_exc_in ∧
      S'.c_bal_out = Function.update S.c_bal_out c (S.c_bal_out c + 1) ∧
      S'.c_bal_in = Function.update S.c_bal_in k (S.c_bal_in k + 1) ∧
      S'.CoreInv := by
  have hc_avail := S.avail_card_ge hinv c
  have hk_avail := S.avail_card_ge hinv (C.σ k)
  have hc_ne : (S.avail c).Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < ((S.avail c).card : ℝ) := lt_of_lt_of_le (by have := C.hm'Rpos; positivity) hc_avail
    exact_mod_cast this)
  have hk_ne : (S.avail (C.σ k)).Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < ((S.avail (C.σ k)).card : ℝ) := lt_of_lt_of_le (by have := C.hm'Rpos; positivity) hk_avail
    exact_mod_cast this)
  -- Markov good set for u ∈ avail c
  let B_u : ℝ := (2 * C.d_pair c * (C.m' : ℝ)) * potB C.G' (C.V' (C.σ c)) (S.D c)
  have hsum_u : ∑ u ∈ S.avail c, incB C.G' (C.V' (C.σ c)) (S.D c) u ≤ B_u :=
    sum_incB_le C.G' (C.V' (C.σ c)) (S.D c) (S.avail c) fun b hb => by
      have hmono : pairArcCard C.G' (S.avail c) {b} ≤ pairArcCard C.G' (C.V' c) {b} :=
        pairArcCard_mono_left C.G' Finset.sdiff_subset b
      exact le_trans (by exact_mod_cast hmono) (C.deg_ub_in c b hb)
  let Good_u := (S.avail c).filter (fun u =>
    incB C.G' (C.V' (C.σ c)) (S.D c) u ≤ 2 * B_u / ((S.avail c).card : ℝ))
  have hGood_u_card : ((S.avail c).card : ℝ) / 2 ≤ (Good_u.card : ℝ) :=
    card_good_inc (S.avail c) (incB C.G' (C.V' (C.σ c)) (S.D c)) hc_ne
      (fun u _ => incB_nonneg _ _ _ u) hsum_u
  -- Markov good set for v ∈ avail (σ k)
  let B_v : ℝ := (2 * C.d_pair k * (C.m' : ℝ)) * potA C.G' (C.V' k) (S.D' k)
  have hsum_v : ∑ v ∈ S.avail (C.σ k), incA C.G' (C.V' k) (S.D' k) v ≤ B_v :=
    sum_incA_le C.G' (C.V' k) (S.D' k) (S.avail (C.σ k)) fun a ha => by
      have hmono : pairArcCard C.G' {a} (S.avail (C.σ k)) ≤ pairArcCard C.G' {a} (C.V' (C.σ k)) :=
        pairArcCard_mono_right C.G' a Finset.sdiff_subset
      exact le_trans (by exact_mod_cast hmono) (C.deg_ub_out k a ha)
  let Good_v := (S.avail (C.σ k)).filter (fun v =>
    incA C.G' (C.V' k) (S.D' k) v ≤ 2 * B_v / ((S.avail (C.σ k)).card : ℝ))
  have hGood_v_card : ((S.avail (C.σ k)).card : ℝ) / 2 ≤ (Good_v.card : ℝ) :=
    card_good_inc (S.avail (C.σ k)) (incA C.G' (C.V' k) (S.D' k)) hk_ne
      (fun v _ => incA_nonneg _ _ _ v) hsum_v
  -- Extract an arc (u, v) ∈ G' between Good_u and Good_v by ε-regularity of (P.cl c, P.cl (σ k))
  simp only [Ctx.R, reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  rcases hR with ⟨hne_ck, hreg_ck, hdens_ck⟩
  have hGood_u_sub : Good_u ⊆ C.P.cl c :=
    (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (C.hV'_sub c))
  have hGood_v_sub : Good_v ⊆ C.P.cl (C.σ k) :=
    (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (C.hV'_sub (C.σ k)))
  have hGood_u_lb : (C.m : ℝ) / 8 ≤ (Good_u.card : ℝ) := by linarith [C.half_m'_le_m]
  have hGood_v_lb : (C.m : ℝ) / 8 ≤ (Good_v.card : ℝ) := by linarith [C.half_m'_le_m]
  have hε_le_eighth : C.ε ≤ 1 / 8 := by linarith [C.hε_le_1e2]
  have hGood_u_sz : C.ε * ((C.P.cl c).card : ℝ) ≤ (Good_u.card : ℝ) := by
    have hcard : (C.P.cl c).card = C.m := C.P.hcard c
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hε_le_eighth (le_of_lt C.hmRpos)
    linarith
  have hGood_v_sz : C.ε * ((C.P.cl (C.σ k)).card : ℝ) ≤ (Good_v.card : ℝ) := by
    have hcard : (C.P.cl (C.σ k)).card = C.m := C.P.hcard (C.σ k)
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hε_le_eighth (le_of_lt C.hmRpos)
    linarith
  have hGood_u_ne : Good_u.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (Good_u.card : ℝ) := lt_of_lt_of_le (by have := C.hmRpos; positivity) hGood_u_lb
    exact_mod_cast this)
  have hGood_v_ne : Good_v.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (Good_v.card : ℝ) := lt_of_lt_of_le (by have := C.hmRpos; positivity) hGood_v_lb
    exact_mod_cast this)
  obtain ⟨u, huG, v, hvG, huvG'⟩ :=
    exists_arc_of_epsRegular (by linarith [C.h100ε, C.hd0]) C.G' (C.P.cl c) (C.P.cl (C.σ k))
      Good_u Good_v hreg_ck hdens_ck hGood_u_sub hGood_v_sub hGood_u_sz hGood_v_sz
      hGood_u_ne hGood_v_ne
  obtain ⟨hu_avail, hu_inc⟩ := Finset.mem_filter.mp huG
  obtain ⟨hv_avail, hv_inc⟩ := Finset.mem_filter.mp hvG
  have hu_V' : u ∈ C.V' c := (Finset.mem_sdiff.mp hu_avail).1
  have hu_not : u ∉ S.D c ∪ S.D' (C.σ.symm c) := (Finset.mem_sdiff.mp hu_avail).2
  have hu_notD : u ∉ S.D c := fun h => hu_not (Finset.mem_union_left _ h)
  have hu_notD' : u ∉ S.D' (C.σ.symm c) := fun h => hu_not (Finset.mem_union_right _ h)
  have hv_V' : v ∈ C.V' (C.σ k) := (Finset.mem_sdiff.mp hv_avail).1
  have hv_not : v ∉ S.D (C.σ k) ∪ S.D' (C.σ.symm (C.σ k)) := (Finset.mem_sdiff.mp hv_avail).2
  have hv_notD : v ∉ S.D (C.σ k) := fun h => hv_not (Finset.mem_union_left _ h)
  have hv_notD' : v ∉ S.D' k := by simpa using fun h => hv_not (Finset.mem_union_right _ h)
  have huv_ne : u ≠ v := by
    intro heq
    subst heq
    exact Finset.disjoint_left.mp (C.hV'_disj hne_ck) hu_V' hv_V'
  have huv_notF : (u, v) ∉ S.F := by
    apply arc_not_mem_of_dOut_zero
    have := (hinv.hdeg_V' c u hu_V').1
    simpa [hu_notD] using this
  let S' : State C :=
    { F := insert (u, v) S.F
      D := Function.update S.D c (insert u (S.D c))
      D' := Function.update S.D' k (insert v (S.D' k))
      abs := S.abs
      c_exc_out := S.c_exc_out
      c_exc_in := S.c_exc_in
      c_bal_out := Function.update S.c_bal_out c (S.c_bal_out c + 1)
      c_bal_in := Function.update S.c_bal_in k (S.c_bal_in k + 1) }
  refine ⟨u, v, S', hu_avail, hv_avail, huvG', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine
    { hF_sub := Finset.insert_subset_iff.mpr ⟨C.hG'sub huvG', hinv.hF_sub⟩
      hF_loop := fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | haF
        · exact huv_ne
        · exact hinv.hF_loop a haF
      hF_no_V0_V0 := fun a b hab ha0 => by
        rcases Finset.mem_insert.mp hab with h | habF
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact absurd ha0 (Finset.disjoint_right.mp (C.hV0_disj c) hu_V')
        · exact hinv.hF_no_V0_V0 a b habF ha0
      habs_sub := hinv.habs_sub
      hD_sub := fun j => by
        dsimp only [S']
        by_cases hj : j = c
        · subst hj; rw [Function.update_same]; exact Finset.insert_subset_iff.mpr ⟨hu_V', hinv.hD_sub j⟩
        · rw [Function.update_noteq hj]; exact hinv.hD_sub j
      hD'_sub := fun j => by
        dsimp only [S']
        by_cases hj : j = k
        · subst hj; rw [Function.update_same]; exact Finset.insert_subset_iff.mpr ⟨hv_V', hinv.hD'_sub j⟩
        · rw [Function.update_noteq hj]; exact hinv.hD'_sub j
      hDD'_disj := fun j => by
        dsimp only [S']
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        by_cases hjc : j = c <;> by_cases hjk : C.σ.symm j = k
        · subst hjc
          have : j = C.σ k := by rw [← hjk, Equiv.apply_symm_apply]
          exact hne_ck this
        · subst hjc
          rw [Function.update_same] at hx1
          rw [Function.update_noteq hjk] at hx2
          rcases Finset.mem_insert.mp hx1 with rfl | hxD
          · exact hu_notD' hx2
          · exact Finset.disjoint_left.mp (hinv.hDD'_disj j) hxD hx2
        · rw [Function.update_noteq hjc] at hx1
          rw [hjk, Function.update_same] at hx2
          have hj_eq : j = C.σ k := by rw [← hjk, Equiv.apply_symm_apply]
          subst hj_eq
          rcases Finset.mem_insert.mp hx2 with rfl | hxD'
          · exact hv_notD hx1
          · exact Finset.disjoint_left.mp (hinv.hDD'_disj (C.σ k)) hx1 (by simpa using hxD')
        · rw [Function.update_noteq hjc] at hx1
          rw [Function.update_noteq hjk] at hx2
          exact Finset.disjoint_left.mp (hinv.hDD'_disj j) hx1 hx2
      hD_card := fun j => by
        dsimp only [S']
        by_cases hj : j = c
        · subst hj
          rw [Function.update_same, Function.update_same, Finset.card_insert_of_not_mem hu_notD,
            hinv.hD_card j]
          omega
        · rw [Function.update_noteq hj, Function.update_noteq hj]
          exact hinv.hD_card j
      hD'_card := fun j => by
        dsimp only [S']
        by_cases hj : j = k
        · subst hj
          rw [Function.update_same, Function.update_same, Finset.card_insert_of_not_mem hv_notD',
            hinv.hD'_card j]
          omega
        · rw [Function.update_noteq hj, Function.update_noteq hj]
          exact hinv.hD'_card j
      h_exc_out_le := hinv.h_exc_out_le
      h_exc_in_le := hinv.h_exc_in_le
      h_bal_out_le := fun j => by
        dsimp only [S']
        by_cases hj : j = c
        · subst hj; rw [Function.update_same]; omega
        · rw [Function.update_noteq hj]; exact hinv.h_bal_out_le j
      h_bal_in_le := fun j => by
        dsimp only [S']
        by_cases hj : j = k
        · subst hj; rw [Function.update_same]; omega
        · rw [Function.update_noteq hj]; exact hinv.h_bal_in_le j
      hdeg_V0 := fun w hw => by
        dsimp only [S']
        have hwu : w ≠ u := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj c) hw hu_V'
        have hwv : w ≠ v := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj (C.σ k)) hw hv_V'
        rw [dOut_insert_arc _ _ _ _ huv_notF, dIn_insert_arc _ _ _ _ huv_notF,
          if_neg hwu, if_neg hwv, add_zero, add_zero]
        exact hinv.hdeg_V0 w hw
      hdeg_V' := fun j w hw => by
        dsimp only [S']
        rw [dOut_insert_arc _ _ _ _ huv_notF, dIn_insert_arc _ _ _ _ huv_notF]
        constructor
        · by_cases hjc : j = c
          · subst hjc
            rw [Function.update_same]
            by_cases hwu : w = u
            · subst hwu
              have := (hinv.hdeg_V' j w hw).1
              simp [hu_notD] at this ⊢
              exact this
            · have := (hinv.hdeg_V' j w hw).1
              simp [hwu] at this ⊢
              exact this
          · rw [Function.update_noteq hjc]
            have hwu : w ≠ u := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV'_disj hjc) hw hu_V'
            simp [hwu, (hinv.hdeg_V' j w hw).1]
        · by_cases hjk : C.σ.symm j = k
          · rw [hjk, Function.update_same]
            by_cases hwv : w = v
            · subst hwv
              have := (hinv.hdeg_V' j w hw).2
              rw [hjk] at this
              simp [hv_notD'] at this ⊢
              exact this
            · have := (hinv.hdeg_V' j w hw).2
              rw [hjk] at this
              simp [hwv] at this ⊢
              exact this
          · rw [Function.update_noteq hjk]
            have hj_ne : j ≠ C.σ k := fun h => hjk (by rw [h, Equiv.symm_apply_apply])
            have hwv : w ≠ v := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV'_disj hj_ne) hw hv_V'
            simp [hwv, (hinv.hdeg_V' j w hw).2]
      hpotA := fun j => by
        dsimp only [S']
        by_cases hj : j = k
        · subst hj
          rw [Function.update_same, Function.update_same, potA_insert C.G' (C.V' j) (S.D' j) hv_notD']
          have hAv_pos : (0 : ℝ) < ((S.avail (C.σ j)).card : ℝ) := lt_of_lt_of_le (by have := C.hm'Rpos; positivity) hk_avail
          have hcoeff : 2 * (2 * C.d_pair j * (C.m' : ℝ)) / ((S.avail (C.σ j)).card : ℝ) ≤
              8 * C.d_pair j := by
            rw [div_le_iff₀ hAv_pos]
            have hp0 : 0 ≤ C.d_pair j := le_of_lt (lt_of_lt_of_le C.hd0 (C.hd_bounds j).1)
            nlinarith [hk_avail]
          have hpot_nonneg : 0 ≤ potA C.G' (C.V' j) (S.D' j) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          have hinc_le : incA C.G' (C.V' j) (S.D' j) v ≤
              (8 * C.d_pair j) * potA C.G' (C.V' j) (S.D' j) := by
            have h1 : 2 * B_v / ((S.avail (C.σ j)).card : ℝ) =
                (2 * (2 * C.d_pair j * (C.m' : ℝ)) / ((S.avail (C.σ j)).card : ℝ)) *
                  potA C.G' (C.V' j) (S.D' j) := by
              dsimp only [B_v]; ring
            rw [h1] at hv_inc
            exact le_trans hv_inc (mul_le_mul_of_nonneg_right hcoeff hpot_nonneg)
          have hstep : potA C.G' (C.V' j) (S.D' j) + incA C.G' (C.V' j) (S.D' j) v ≤
              Real.exp (8 * C.d_pair j) * potA C.G' (C.V' j) (S.D' j) := by
            calc potA C.G' (C.V' j) (S.D' j) + incA C.G' (C.V' j) (S.D' j) v
                ≤ (1 + 8 * C.d_pair j) * potA C.G' (C.V' j) (S.D' j) := by linarith
              _ ≤ Real.exp (8 * C.d_pair j) * potA C.G' (C.V' j) (S.D' j) :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8 * C.d_pair j)]) hpot_nonneg
          calc potA C.G' (C.V' j) (S.D' j) + incA C.G' (C.V' j) (S.D' j) v
              ≤ Real.exp (8 * C.d_pair j) * potA C.G' (C.V' j) (S.D' j) := hstep
            _ ≤ Real.exp (8 * C.d_pair j) *
                ((C.m' : ℝ) * Real.exp ((8 * (S.c_exc_in j : ℝ) / C.α + 8 * (S.c_bal_in j : ℝ)) * C.d_pair j)) :=
                mul_le_mul_of_nonneg_left (hinv.hpotA j) (le_of_lt (Real.exp_pos _))
            _ = (C.m' : ℝ) * Real.exp ((8 * (S.c_exc_in j : ℝ) / C.α +
                  8 * ((S.c_bal_in j + 1 : ℕ) : ℝ)) * C.d_pair j) := by
                push_cast
                rw [mul_left_comm, ← Real.exp_add]
                congr 2; ring
        · rw [Function.update_noteq hj, Function.update_noteq hj]
          exact hinv.hpotA j
      hpotB := fun j => by
        dsimp only [S']
        by_cases hj : j = c
        · subst hj
          rw [Function.update_same, Function.update_same, potB_insert C.G' (C.V' (C.σ j)) (S.D j) hu_notD]
          have hAu_pos : (0 : ℝ) < ((S.avail j).card : ℝ) := lt_of_lt_of_le (by have := C.hm'Rpos; positivity) hc_avail
          have hcoeff : 2 * (2 * C.d_pair j * (C.m' : ℝ)) / ((S.avail j).card : ℝ) ≤
              8 * C.d_pair j := by
            rw [div_le_iff₀ hAu_pos]
            have hp0 : 0 ≤ C.d_pair j := le_of_lt (lt_of_lt_of_le C.hd0 (C.hd_bounds j).1)
            nlinarith [hc_avail]
          have hpot_nonneg : 0 ≤ potB C.G' (C.V' (C.σ j)) (S.D j) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          have hinc_le : incB C.G' (C.V' (C.σ j)) (S.D j) u ≤
              (8 * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := by
            have h1 : 2 * B_u / ((S.avail j).card : ℝ) =
                (2 * (2 * C.d_pair j * (C.m' : ℝ)) / ((S.avail j).card : ℝ)) *
                  potB C.G' (C.V' (C.σ j)) (S.D j) := by
              dsimp only [B_u]; ring
            rw [h1] at hu_inc
            exact le_trans hu_inc (mul_le_mul_of_nonneg_right hcoeff hpot_nonneg)
          have hstep : potB C.G' (C.V' (C.σ j)) (S.D j) + incB C.G' (C.V' (C.σ j)) (S.D j) u ≤
              Real.exp (8 * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := by
            calc potB C.G' (C.V' (C.σ j)) (S.D j) + incB C.G' (C.V' (C.σ j)) (S.D j) u
                ≤ (1 + 8 * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := by linarith
              _ ≤ Real.exp (8 * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8 * C.d_pair j)]) hpot_nonneg
          calc potB C.G' (C.V' (C.σ j)) (S.D j) + incB C.G' (C.V' (C.σ j)) (S.D j) u
              ≤ Real.exp (8 * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := hstep
            _ ≤ Real.exp (8 * C.d_pair j) *
                ((C.m' : ℝ) * Real.exp ((8 * (S.c_exc_out j : ℝ) / C.α + 8 * (S.c_bal_out j : ℝ)) * C.d_pair j)) :=
                mul_le_mul_of_nonneg_left (hinv.hpotB j) (le_of_lt (Real.exp_pos _))
            _ = (C.m' : ℝ) * Real.exp ((8 * (S.c_exc_out j : ℝ) / C.α +
                  8 * ((S.c_bal_out j + 1 : ℕ) : ℝ)) * C.d_pair j) := by
                push_cast
                rw [mul_left_comm, ← Real.exp_add]
                congr 2; ring
        · rw [Function.update_noteq hj, Function.update_noteq hj]
          exact hinv.hpotB j }

/-- Add balancing edges along a `Nodup` right-shifted walk `w` from `a` to `b`, preserving
`CoreInv`, growing `F/D/D'`, recording a chain witness along `w`, and updating `|D|` vs `|D'|`
by `+1` at `D a` and `+1` at `D' b` (net zero elsewhere). -/
lemma add_balancing_walk (w : List (Fin C.L)) :
    ∀ (S : State C) (a b : Fin C.L),
      S.CoreInv →
      w.Nodup →
      w.head? = some a →
      w.getLast? = some b →
      w.Chain' (fun u v => (u, C.σ v) ∈ C.R) →
      (∀ x ∈ w.dropLast, S.c_bal_out x < C.q_bal) →
      (∀ x ∈ w.tail, S.c_bal_in x < C.q_bal) →
      ∃ S' : State C,
        S'.CoreInv ∧
        S.F ⊆ S'.F ∧
        (∀ k, S.D k ⊆ S'.D k) ∧
        (∀ k, S.D' k ⊆ S'.D' k) ∧
        S'.abs = S.abs ∧
        S'.c_exc_out = S.c_exc_out ∧
        S'.c_exc_in = S.c_exc_in ∧
        (∑ k : Fin C.L, S'.c_bal_out k) = (∑ k : Fin C.L, S.c_bal_out k) + (w.length - 1) ∧
        (∑ k : Fin C.L, S'.c_bal_in k) = (∑ k : Fin C.L, S.c_bal_in k) + (w.length - 1) ∧
        (∀ k : Fin C.L,
          ((S'.D k).card : ℤ) - ((S'.D' k).card : ℤ) =
            ((S.D k).card : ℤ) - ((S.D' k).card : ℤ) +
              (if k = a then 1 else 0) - (if k = b then 1 else 0)) ∧
        w.Chain' (fun c k => ∃ u ∈ S'.D c, ∃ v ∈ S'.D' k, (u, v) ∈ S'.F) := by
  induction w with
  | nil =>
    intro S a b _ _ hh
    simp at hh
  | cons x t ih =>
    intro S a b hinv hnodup hh hl hchain hlt_out hlt_in
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      refine ⟨S, hinv, Finset.Subset.rfl, fun _ => Finset.Subset.rfl, fun _ => Finset.Subset.rfl,
        rfl, rfl, rfl, by simp, by simp, fun k => by simp, List.chain'_singleton x⟩
    | cons y ts =>
      have hxy : (x, C.σ y) ∈ C.R := (List.chain_cons.mp hchain).1
      have hchain_tail : (y :: ts).Chain' (fun u v => (u, C.σ v) ∈ C.R) := List.Chain'.tail hchain
      have hnodup_cons := List.nodup_cons.mp hnodup
      have hx_not_tail : x ∉ (y :: ts) := hnodup_cons.1
      have hnodup_tail : (y :: ts).Nodup := hnodup_cons.2
      have hy_not_ts : y ∉ ts := (List.nodup_cons.mp hnodup_tail).1
      have hx_lt : S.c_bal_out x < C.q_bal := by
        apply hlt_out
        simp [List.dropLast_cons_of_ne_nil]
      have hy_lt : S.c_bal_in y < C.q_bal := by
        apply hlt_in
        simp
      obtain ⟨u, v, S1, hu_av, hv_av, _, hF1, hD1, hD'1, habs1, hexcO1, hexcI1, hbalO1, hbalI1, hinv1⟩ :=
        S.add_balancing_edge hinv x y hxy hx_lt hy_lt
      have hlast_tail : (y :: ts).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hl
      have hlt_out1 : ∀ z ∈ (y :: ts).dropLast, S1.c_bal_out z < C.q_bal := by
        intro z hz
        have hz_mem : z ∈ y :: ts := List.dropLast_subset _ hz
        have hzx : z ≠ x := fun h => hx_not_tail (h ▸ hz_mem)
        rw [hbalO1, Function.update_noteq hzx]
        apply hlt_out
        simp [List.dropLast_cons_of_ne_nil, hz]
      have hlt_in1 : ∀ z ∈ (y :: ts).tail, S1.c_bal_in z < C.q_bal := by
        intro z hz
        simp only [List.tail_cons] at hz
        have hzy : z ≠ y := fun h => hy_not_ts (h ▸ hz)
        rw [hbalI1, Function.update_noteq hzy]
        apply hlt_in
        simp [hz]
      obtain ⟨S2, hinv2, hF2, hD2, hD'2, habs2, hexcO2, hexcI2, hsumO2, hsumI2, hdiff2, hch2⟩ :=
        ih S1 y b hinv1 hnodup_tail rfl hlast_tail hchain_tail hlt_out1 hlt_in1
      have hu_notD : u ∉ S.D x := fun hm =>
        (Finset.mem_sdiff.mp hu_av).2 (Finset.mem_union_left _ hm)
      have hv_notD' : v ∉ S.D' y := fun hm => by
        have h1 := (Finset.mem_sdiff.mp hv_av).2
        apply h1
        apply Finset.mem_union_right
        simpa [Equiv.symm_apply_apply] using hm
      have hF_sub : S.F ⊆ S2.F := (Finset.subset_insert _ _).trans (hF1 ▸ hF2)
      have hD_sub : ∀ k, S.D k ⊆ S2.D k := fun k => by
        refine Finset.Subset.trans ?_ (hD2 k)
        rw [hD1]
        by_cases hkx : k = x
        · subst hkx; rw [Function.update_same]; exact Finset.subset_insert _ _
        · rw [Function.update_noteq hkx]
      have hD'_sub : ∀ k, S.D' k ⊆ S2.D' k := fun k => by
        refine Finset.Subset.trans ?_ (hD'2 k)
        rw [hD'1]
        by_cases hky : k = y
        · subst hky; rw [Function.update_same]; exact Finset.subset_insert _ _
        · rw [Function.update_noteq hky]
      have hsum_upd : ∀ (f : Fin C.L → ℕ) (i : Fin C.L),
          (∑ k : Fin C.L, Function.update f i (f i + 1) k) = (∑ k : Fin C.L, f k) + 1 := by
        intro f i
        rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
        have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        omega
      have hsumO : (∑ k : Fin C.L, S2.c_bal_out k) =
          (∑ k : Fin C.L, S.c_bal_out k) + ((x :: y :: ts).length - 1) := by
        rw [hsumO2, hbalO1, hsum_upd]
        simp only [List.length_cons]
        omega
      have hsumI : (∑ k : Fin C.L, S2.c_bal_in k) =
          (∑ k : Fin C.L, S.c_bal_in k) + ((x :: y :: ts).length - 1) := by
        rw [hsumI2, hbalI1, hsum_upd]
        simp only [List.length_cons]
        omega
      have hdiff1 : ∀ k : Fin C.L,
          ((S1.D k).card : ℤ) - ((S1.D' k).card : ℤ) =
            ((S.D k).card : ℤ) - ((S.D' k).card : ℤ) +
              (if k = x then 1 else 0) - (if k = y then 1 else 0) := by
        intro k
        have hDk : ((S1.D k).card : ℤ) = ((S.D k).card : ℤ) + (if k = x then 1 else 0) := by
          rw [hD1]
          by_cases hkx : k = x
          · subst hkx; rw [Function.update_same, Finset.card_insert_of_not_mem hu_notD]; simp
          · rw [Function.update_noteq hkx]; simp [hkx]
        have hD'k : ((S1.D' k).card : ℤ) = ((S.D' k).card : ℤ) + (if k = y then 1 else 0) := by
          rw [hD'1]
          by_cases hky : k = y
          · subst hky; rw [Function.update_same, Finset.card_insert_of_not_mem hv_notD']; simp
          · rw [Function.update_noteq hky]; simp [hky]
        linarith
      have hdiff : ∀ k : Fin C.L,
          ((S2.D k).card : ℤ) - ((S2.D' k).card : ℤ) =
            ((S.D k).card : ℤ) - ((S.D' k).card : ℤ) +
              (if k = x then 1 else 0) - (if k = b then 1 else 0) := by
        intro k
        linarith [hdiff2 k, hdiff1 k]
      have hch_xy : ∃ u' ∈ S2.D x, ∃ v' ∈ S2.D' y, (u', v') ∈ S2.F := by
        refine ⟨u, hD2 x ?_, v, hD'2 y ?_, hF2 ?_⟩
        · rw [hD1, Function.update_same]; exact Finset.mem_insert_self _ _
        · rw [hD'1, Function.update_same]; exact Finset.mem_insert_self _ _
        · rw [hF1]; exact Finset.mem_insert_self _ _
      exact ⟨S2, hinv2, hF_sub, hD_sub, hD'_sub, habs2.trans habs1,
        hexcO2.trans hexcO1, hexcI2.trans hexcI1, hsumO, hsumI, hdiff,
        List.chain_cons.mpr ⟨hch_xy, hch2⟩⟩

lemma chain'_mono {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b)
    {w : List α} (hw : w.Chain' r) : w.Chain' s := by
  induction w with
  | nil => exact List.chain'_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.chain'_singleton a
    | cons b ts =>
      rcases List.chain_cons.mp hw with ⟨hab, htail⟩
      exact List.chain_cons.mpr ⟨hrs a b hab, ih htail⟩

/-- Phase 1 (Connectivity): starting from `init C`, add balanced pairs of right-shifted walks
between `z0 = ⟨0, hLpos⟩` and every cluster `i : Fin C.L`. -/
lemma add_connectivity_phase (C : Ctx V) :
    ∃ S : State C,
      S.CoreInv ∧
      S.Balanced ∧
      S.abs = ∅ ∧
      S.c_exc_out = (fun _ => 0) ∧
      S.c_exc_in = (fun _ => 0) ∧
      (∑ k : Fin C.L, S.c_bal_out k) ≤ 2 * C.L * C.K ∧
      (∑ k : Fin C.L, S.c_bal_in k) ≤ 2 * C.L * C.K ∧
      (∀ i : Fin C.L,
        ∃ w : List (Fin C.L),
          w.head? = some ⟨0, C.hLpos⟩ ∧
          w.getLast? = some i ∧
          w.Chain' (fun c k => ∃ u ∈ S.D c, ∃ v ∈ S.D' k, (u, v) ∈ S.F)) := by
  let z0 : Fin C.L := ⟨0, C.hLpos⟩
  have hK_lt_q : ∀ m : ℕ, m ≤ 2 * C.L * C.K + C.K → m < C.q_bal := by
    intro m hm
    have h1 : (m : ℝ) ≤ (2 * C.L * C.K + C.K : ℝ) := by exact_mod_cast hm
    have hL1 : (1 : ℝ) ≤ (C.L : ℝ) := by
      have : 1 ≤ C.L := C.hLpos
      exact_mod_cast this
    have h2 : (2 * C.L * C.K + C.K : ℝ) < (4 * C.L * (Nat.ceil (8 / C.ν) + 5) : ℝ) := by
      have hKdef : (C.K : ℝ) = (Nat.ceil (8 / C.ν) : ℝ) + 3 := by
        unfold Ctx.K; push_cast; ring
      rw [hKdef]
      nlinarith
    have h3 : (4 * C.L * (Nat.ceil (8 / C.ν) + 5) : ℝ) ≤ (1000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) :=
      C.hm'_conn
    have h4 : (2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) ≤ (C.q_bal : ℝ) := C.q_bal_ge
    have hpos : (0 : ℝ) < (1000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by
      have := C.hε0; have := C.hν0; have := C.hm'Rpos; positivity
    have h2x : (2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) = 2 * ((1000 * C.ε / C.ν ^ 2) * (C.m' : ℝ)) := by ring
    have hltR : (m : ℝ) < (C.q_bal : ℝ) := by linarith
    exact_mod_cast hltR
  have hstep : ∀ (l : List (Fin C.L)), l.length ≤ C.L →
      ∃ S : State C,
        S.CoreInv ∧
        S.Balanced ∧
        S.abs = ∅ ∧
        S.c_exc_out = (fun _ => 0) ∧
        S.c_exc_in = (fun _ => 0) ∧
        (∑ k : Fin C.L, S.c_bal_out k) ≤ 2 * l.length * C.K ∧
        (∑ k : Fin C.L, S.c_bal_in k) ≤ 2 * l.length * C.K ∧
        (∀ i ∈ l,
          ∃ w : List (Fin C.L),
            w.head? = some z0 ∧
            w.getLast? = some i ∧
            w.Chain' (fun c k => ∃ u ∈ S.D c, ∃ v ∈ S.D' k, (u, v) ∈ S.F)) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨init C, init_coreInv C, init_balanced C, rfl, rfl, rfl,
        by simp [init], by simp [init], fun _ h => by simp at h⟩
    | cons i rest ih =>
      intro hlen
      have hlen_rest : rest.length ≤ C.L := by simp only [List.length_cons] at hlen; omega
      obtain ⟨S, hinv, hbal, habs, hexcO, hexcI, hsumO, hsumI, hconn⟩ := ih hlen_rest
      obtain ⟨w1, hw1_nd, hw1_h, hw1_l, hw1_len, _, hw1_ch⟩ :=
        exists_right_shifted_walk C.hα0 C.hν0 C.hντ C.h100τ C.hL2 C.R C.hRexp C.hRdeg C.σ ∅
          (by simp; have := C.hν0; positivity) z0 i (by simp) (by simp)
      have hlt_O : ∀ x ∈ w1.dropLast, S.c_bal_out x < C.q_bal := fun x _ => by
        apply hK_lt_q
        have hle1 : S.c_bal_out x ≤ ∑ k : Fin C.L, S.c_bal_out k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have hle2 : 2 * rest.length * C.K ≤ 2 * C.L * C.K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen_rest)
        omega
      have hlt_I : ∀ x ∈ w1.tail, S.c_bal_in x < C.q_bal := fun x _ => by
        apply hK_lt_q
        have hle1 : S.c_bal_in x ≤ ∑ k : Fin C.L, S.c_bal_in k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have hle2 : 2 * rest.length * C.K ≤ 2 * C.L * C.K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen_rest)
        omega
      obtain ⟨S1, hinv1, hF1, hD1, hD'1, habs1, hexcO1, hexcI1, hsumO1, hsumI1, hdiff1, hch1⟩ :=
        add_balancing_walk w1 S z0 i hinv hw1_nd hw1_h hw1_l hw1_ch hlt_O hlt_I
      obtain ⟨w2, hw2_nd, hw2_h, hw2_l, hw2_len, _, hw2_ch⟩ :=
        exists_right_shifted_walk C.hα0 C.hν0 C.hντ C.h100τ C.hL2 C.R C.hRexp C.hRdeg C.σ ∅
          (by simp; have := C.hν0; positivity) i z0 (by simp) (by simp)
      have hw1_len' : w1.length - 1 ≤ C.K := by unfold Ctx.K; omega
      have hw2_len' : w2.length - 1 ≤ C.K := by unfold Ctx.K; omega
      have hlt_O1 : ∀ x ∈ w2.dropLast, S1.c_bal_out x < C.q_bal := fun x _ => by
        apply hK_lt_q
        have hle1 : S1.c_bal_out x ≤ ∑ k : Fin C.L, S1.c_bal_out k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have hle2 : 2 * rest.length * C.K ≤ 2 * C.L * C.K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen_rest)
        omega
      have hlt_I1 : ∀ x ∈ w2.tail, S1.c_bal_in x < C.q_bal := fun x _ => by
        apply hK_lt_q
        have hle1 : S1.c_bal_in x ≤ ∑ k : Fin C.L, S1.c_bal_in k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have hle2 : 2 * rest.length * C.K ≤ 2 * C.L * C.K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen_rest)
        omega
      obtain ⟨S2, hinv2, hF2, hD2, hD'2, habs2, hexcO2, hexcI2, hsumO2, hsumI2, hdiff2, _⟩ :=
        add_balancing_walk w2 S1 i z0 hinv1 hw2_nd hw2_h hw2_l hw2_ch hlt_O1 hlt_I1
      have hbal2 : S2.Balanced := fun k => by
        have h0 : ((S.D k).card : ℤ) - ((S.D' k).card : ℤ) = 0 := by rw [hbal k]; ring
        have h := hdiff2 k
        rw [hdiff1 k, h0] at h
        have hsub0 : ((S2.D k).card : ℤ) - ((S2.D' k).card : ℤ) = 0 := by linarith
        omega
      refine ⟨S2, hinv2, hbal2, habs2.trans (habs1.trans habs),
        hexcO2.trans (hexcO1.trans hexcO), hexcI2.trans (hexcI1.trans hexcI), ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        have hdist : 2 * (rest.length + 1) * C.K = 2 * rest.length * C.K + C.K + C.K := by ring
        omega
      · simp only [List.length_cons]
        have hdist : 2 * (rest.length + 1) * C.K = 2 * rest.length * C.K + C.K + C.K := by ring
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj_rest
        · refine ⟨w1, hw1_h, hw1_l, chain'_mono ?_ hch1⟩
          intro c k ⟨u, hu, v, hv, huv⟩
          exact ⟨u, hD2 c hu, v, hD'2 k hv, hF2 huv⟩
        · obtain ⟨w, wh, wl, wch⟩ := hconn j hj_rest
          refine ⟨w, wh, wl, chain'_mono ?_ wch⟩
          intro c k ⟨u, hu, v, hv, huv⟩
          exact ⟨u, hD2 c (hD1 c hu), v, hD'2 k (hD'1 k hv), hF2 (hF1 huv)⟩
  let allList : List (Fin C.L) := (Finset.univ : Finset (Fin C.L)).toList
  have hall_len : allList.length ≤ C.L := by
    simp [allList]
  obtain ⟨S, hinv, hbal, habs, hexcO, hexcI, hsumO, hsumI, hconn⟩ := hstep allList hall_len
  have hsumO' : (∑ k : Fin C.L, S.c_bal_out k) ≤ 2 * C.L * C.K :=
    le_trans hsumO (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hall_len))
  have hsumI' : (∑ k : Fin C.L, S.c_bal_in k) ≤ 2 * C.L * C.K :=
    le_trans hsumI (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hall_len))
  refine ⟨S, hinv, hbal, habs, hexcO, hexcI, hsumO', hsumI', fun i => hconn i ?_⟩
  simp [allList]

set_option maxHeartbeats 2000000 in
/-- Absorb a single exceptional/trimmed vertex `x ∈ C.V0 \ S.abs` via a 2-arc path `u → x → w`
followed by a short right-shifted balancing walk from `σ⁻¹ b` to `a`, preserving `CoreInv` and
`Balanced`. -/
lemma absorb_one_exc (hinv : S.CoreInv) (hbal : S.Balanced)
    (hsum_exc_out : (∑ k : Fin C.L, S.c_exc_out k) = S.abs.card)
    (hsum_exc_in : (∑ k : Fin C.L, S.c_exc_in k) = S.abs.card)
    (hsum_bal_out : (∑ k : Fin C.L, S.c_bal_out k) ≤ 2 * C.L * C.K + S.abs.card * C.K)
    (hsum_bal_in : (∑ k : Fin C.L, S.c_bal_in k) ≤ 2 * C.L * C.K + S.abs.card * C.K)
    (x : V) (hx0 : x ∈ C.V0) (hx_not : x ∉ S.abs) :
    ∃ S' : State C,
      S'.CoreInv ∧
      S'.Balanced ∧
      S.F ⊆ S'.F ∧
      (∀ k, S.D k ⊆ S'.D k) ∧
      (∀ k, S.D' k ⊆ S'.D' k) ∧
      S'.abs = insert x S.abs ∧
      (∑ k : Fin C.L, S'.c_exc_out k) = S'.abs.card ∧
      (∑ k : Fin C.L, S'.c_exc_in k) = S'.abs.card ∧
      (∑ k : Fin C.L, S'.c_bal_out k) ≤ 2 * C.L * C.K + S'.abs.card * C.K ∧
      (∑ k : Fin C.L, S'.c_bal_in k) ≤ 2 * C.L * C.K + S'.abs.card * C.K := by
  have habs_le_V0 : (S.abs.card : ℝ) ≤ (C.V0.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card hinv.habs_sub
  have hV0_le_Lm' : (C.V0.card : ℝ) ≤ 8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) := by
    have h1 := C.V0_card_le
    have h2 := C.n_le_four_thirds_Lm'
    nlinarith [C.hε0]
  -- 1. Bound |Bad_exc_out|, |Bad_exc_in|, and |S.badBal|
  let Bad_exc_out : Finset (Fin C.L) := Finset.univ.filter (fun k => C.q_exc ≤ S.c_exc_out k)
  let Bad_exc_in : Finset (Fin C.L) := Finset.univ.filter (fun k => C.q_exc ≤ S.c_exc_in k)
  have hBad_exc_out : (Bad_exc_out.card : ℝ) ≤ (C.α / 4) * (C.L : ℝ) := by
    have hmul : Bad_exc_out.card * C.q_exc ≤ ∑ k : Fin C.L, S.c_exc_out k := by
      calc Bad_exc_out.card * C.q_exc
          = ∑ _k ∈ Bad_exc_out, C.q_exc := by simp
        _ ≤ ∑ k ∈ Bad_exc_out, S.c_exc_out k :=
            Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
        _ ≤ ∑ k : Fin C.L, S.c_exc_out k :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hmulR : (Bad_exc_out.card : ℝ) * (C.q_exc : ℝ) ≤ 8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) := by
      have h1 : (Bad_exc_out.card : ℝ) * (C.q_exc : ℝ) ≤ (S.abs.card : ℝ) := by
        rw [← hsum_exc_out]; exact_mod_cast hmul
      linarith
    have h2 : (Bad_exc_out.card : ℝ) * ((50 * C.ε / C.α) * (C.m' : ℝ)) ≤
        8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left C.q_exc_ge (Nat.cast_nonneg _)) hmulR
    have hfac_pos : (0 : ℝ) < (50 * C.ε / C.α) * (C.m' : ℝ) := by
      have := C.hε0; have := C.hα0; have := C.hm'Rpos; positivity
    have h3 : (Bad_exc_out.card : ℝ) ≤ (8 * C.ε * (C.L : ℝ) * (C.m' : ℝ)) /
        ((50 * C.ε / C.α) * (C.m' : ℝ)) := (le_div_iff₀ hfac_pos).mpr h2
    have h4 : (8 * C.ε * (C.L : ℝ) * (C.m' : ℝ)) / ((50 * C.ε / C.α) * (C.m' : ℝ)) =
        (8 / 50) * C.α * (C.L : ℝ) := by
      have hεne : C.ε ≠ 0 := ne_of_gt C.hε0
      have hαne : C.α ≠ 0 := ne_of_gt C.hα0
      have hm'ne : (C.m' : ℝ) ≠ 0 := ne_of_gt C.hm'Rpos
      field_simp; ring
    rw [h4] at h3
    nlinarith [C.hα0]
  have hBad_exc_in : (Bad_exc_in.card : ℝ) ≤ (C.α / 4) * (C.L : ℝ) := by
    have hmul : Bad_exc_in.card * C.q_exc ≤ ∑ k : Fin C.L, S.c_exc_in k := by
      calc Bad_exc_in.card * C.q_exc
          = ∑ _k ∈ Bad_exc_in, C.q_exc := by simp
        _ ≤ ∑ k ∈ Bad_exc_in, S.c_exc_in k :=
            Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
        _ ≤ ∑ k : Fin C.L, S.c_exc_in k :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hmulR : (Bad_exc_in.card : ℝ) * (C.q_exc : ℝ) ≤ 8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) := by
      have h1 : (Bad_exc_in.card : ℝ) * (C.q_exc : ℝ) ≤ (S.abs.card : ℝ) := by
        rw [← hsum_exc_in]; exact_mod_cast hmul
      linarith
    have h2 : (Bad_exc_in.card : ℝ) * ((50 * C.ε / C.α) * (C.m' : ℝ)) ≤
        8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left C.q_exc_ge (Nat.cast_nonneg _)) hmulR
    have hfac_pos : (0 : ℝ) < (50 * C.ε / C.α) * (C.m' : ℝ) := by
      have := C.hε0; have := C.hα0; have := C.hm'Rpos; positivity
    have h3 : (Bad_exc_in.card : ℝ) ≤ (8 * C.ε * (C.L : ℝ) * (C.m' : ℝ)) /
        ((50 * C.ε / C.α) * (C.m' : ℝ)) := (le_div_iff₀ hfac_pos).mpr h2
    have h4 : (8 * C.ε * (C.L : ℝ) * (C.m' : ℝ)) / ((50 * C.ε / C.α) * (C.m' : ℝ)) =
        (8 / 50) * C.α * (C.L : ℝ) := by
      have hεne : C.ε ≠ 0 := ne_of_gt C.hε0
      have hαne : C.α ≠ 0 := ne_of_gt C.hα0
      have hm'ne : (C.m' : ℝ) ≠ 0 := ne_of_gt C.hm'Rpos
      field_simp; ring
    rw [h4] at h3
    nlinarith [C.hα0]
  have hbal_tot_bound : ((∑ k : Fin C.L, S.c_bal_out k : ℕ) : ℝ) +
      ((∑ k : Fin C.L, S.c_bal_in k : ℕ) : ℝ) ≤
      (194 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) := by
    have h1 : ((∑ k : Fin C.L, S.c_bal_out k : ℕ) : ℝ) ≤
        2 * (C.L : ℝ) * (C.K : ℝ) + (S.abs.card : ℝ) * (C.K : ℝ) := by exact_mod_cast hsum_bal_out
    have h2 : ((∑ k : Fin C.L, S.c_bal_in k : ℕ) : ℝ) ≤
        2 * (C.L : ℝ) * (C.K : ℝ) + (S.abs.card : ℝ) * (C.K : ℝ) := by exact_mod_cast hsum_bal_in
    have hterm1 : 4 * (C.L : ℝ) * (C.K : ℝ) ≤ (2 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) := by
      have hK_le : (C.K : ℝ) ≤ (Nat.ceil (8 / C.ν) + 5 : ℝ) := by
        unfold Ctx.K; push_cast; linarith
      have ha : 4 * (C.K : ℝ) ≤ (C.ε / C.ν) * (C.m : ℝ) := by
        linarith [C.hm'_conn_tot]
      have hb : (C.ε / C.ν) * (C.m : ℝ) ≤ (2 * C.ε / C.ν) * (C.m' : ℝ) := by
        have hpos : 0 ≤ C.ε / C.ν := by have := C.hε0; have := C.hν0; positivity
        have hmul := mul_le_mul_of_nonneg_left C.half_m'_le_m hpos
        have hr1 : 2 * ((C.ε / C.ν) * ((C.m : ℝ) / 2)) = (C.ε / C.ν) * (C.m : ℝ) := by ring
        have hr2 : 2 * ((C.ε / C.ν) * (C.m' : ℝ)) = (2 * C.ε / C.ν) * (C.m' : ℝ) := by ring
        linarith
      have hc : 4 * (C.K : ℝ) ≤ (2 * C.ε / C.ν) * (C.m' : ℝ) := le_trans ha hb
      have hd := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg C.L)
      linarith
    have hterm2 : 2 * (S.abs.card : ℝ) * (C.K : ℝ) ≤
        (192 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) := by
      have hA : (S.abs.card : ℝ) ≤ 8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) := le_trans habs_le_V0 hV0_le_Lm'
      have hB : (C.K : ℝ) ≤ 12 / C.ν := C.K_le_twelve_div_ν
      have hmul := mul_le_mul hA hB (Nat.cast_nonneg _)
        (by have := C.hε0; positivity)
      have hring : 2 * (8 * C.ε * (C.L : ℝ) * (C.m' : ℝ) * (12 / C.ν)) =
          (192 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) := by ring
      linarith
    have hsum_r : (2 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) +
        (192 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) =
        (194 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) := by ring
    linarith
  have hBad_bal : (S.badBal.card : ℝ) ≤ (C.ν / 8) * (C.L : ℝ) := by
    have hmul : S.badBal.card * C.q_bal ≤
        (∑ k : Fin C.L, S.c_bal_out k) + (∑ k : Fin C.L, S.c_bal_in k) := by
      calc S.badBal.card * C.q_bal
          = ∑ _k ∈ S.badBal, C.q_bal := by simp
        _ ≤ ∑ k ∈ S.badBal, (S.c_bal_out k + S.c_bal_in k) :=
            Finset.sum_le_sum (fun k hk => by
              rcases (Finset.mem_filter.mp hk).2 with h1 | h2 <;> omega)
        _ ≤ ∑ k : Fin C.L, (S.c_bal_out k + S.c_bal_in k) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = (∑ k : Fin C.L, S.c_bal_out k) + (∑ k : Fin C.L, S.c_bal_in k) :=
            Finset.sum_add_distrib
    have hmulR : (S.badBal.card : ℝ) * (C.q_bal : ℝ) ≤
        (194 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) := by
      have h1 : (S.badBal.card : ℝ) * (C.q_bal : ℝ) ≤
          ((∑ k : Fin C.L, S.c_bal_out k : ℕ) : ℝ) + ((∑ k : Fin C.L, S.c_bal_in k : ℕ) : ℝ) := by
        exact_mod_cast hmul
      exact le_trans h1 hbal_tot_bound
    have h2 : (S.badBal.card : ℝ) * ((2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ)) ≤
        (194 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left C.q_bal_ge (Nat.cast_nonneg _)) hmulR
    have hfac_pos : (0 : ℝ) < (2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by
      have := C.hε0; have := C.hν0; have := C.hm'Rpos; positivity
    have h3 : (S.badBal.card : ℝ) ≤ ((194 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ)) /
        ((2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ)) := (le_div_iff₀ hfac_pos).mpr h2
    have h4 : ((194 * C.ε / C.ν) * (C.L : ℝ) * (C.m' : ℝ)) /
        ((2000 * C.ε / C.ν ^ 2) * (C.m' : ℝ)) = (194 / 2000) * C.ν * (C.L : ℝ) := by
      have hεne : C.ε ≠ 0 := ne_of_gt C.hε0
      have hνne : C.ν ≠ 0 := ne_of_gt C.hν0
      have hm'ne : (C.m' : ℝ) ≠ 0 := ne_of_gt C.hm'Rpos
      field_simp
      ring
    rw [h4] at h3
    nlinarith [C.hν0]
  -- 2. Bound total deleted vertices ∑ (|D k| + |D' k|) ≤ (C.α / 20) * C.n
  have hdel_tot : ((∑ k : Fin C.L, (S.D k).card : ℕ) : ℝ) +
      ((∑ k : Fin C.L, (S.D' k).card : ℕ) : ℝ) ≤ (C.α / 20) * (C.n : ℝ) := by
    have hsumD : (∑ k : Fin C.L, (S.D k).card) =
        (∑ k : Fin C.L, S.c_exc_out k) + (∑ k : Fin C.L, S.c_bal_out k) := by
      simp_rw [hinv.hD_card, Finset.sum_add_distrib]
    have hsumD' : (∑ k : Fin C.L, (S.D' k).card) =
        (∑ k : Fin C.L, S.c_exc_in k) + (∑ k : Fin C.L, S.c_bal_in k) := by
      simp_rw [hinv.hD'_card, Finset.sum_add_distrib]
    rw [hsumD, hsumD', hsum_exc_out, hsum_exc_in, Nat.cast_add, Nat.cast_add]
    have hε_le_α : 6 * C.ε ≤ C.α / 1000 := by
      linarith [C.hε0, C.h100ε, C.hdα]
    have h194 : 194 * C.ε / C.ν ≤ C.α / 100 := by
      rw [div_le_iff₀ C.hν0]
      have h1 : 194 * C.ε ≤ C.ν ^ 2 := by linarith [C.h200ε, C.hε0]
      have h2 : C.ν ^ 2 ≤ (C.α / 100) * C.ν := by
        have := C.hν_le_α
        nlinarith [C.hν0]
      linarith
    have hbal_n : ((∑ k : Fin C.L, S.c_bal_out k : ℕ) : ℝ) +
        ((∑ k : Fin C.L, S.c_bal_in k : ℕ) : ℝ) ≤ (C.α / 100) * (C.n : ℝ) := by
      calc ((∑ k : Fin C.L, S.c_bal_out k : ℕ) : ℝ) + ((∑ k : Fin C.L, S.c_bal_in k : ℕ) : ℝ)
          ≤ (194 * C.ε / C.ν) * ((C.L : ℝ) * (C.m' : ℝ)) := by linarith [hbal_tot_bound]
        _ ≤ (C.α / 100) * (C.n : ℝ) :=
            mul_le_mul h194 C.Lm'_le_n (by positivity) (by linarith [C.hα0])
    have habs_n : (S.abs.card : ℝ) ≤ (C.α / 1000) * (C.n : ℝ) := by
      calc (S.abs.card : ℝ) ≤ (C.V0.card : ℝ) := habs_le_V0
        _ ≤ 6 * C.ε * (C.n : ℝ) := C.V0_card_le
        _ ≤ (C.α / 1000) * (C.n : ℝ) := mul_le_mul_of_nonneg_right hε_le_α (Nat.cast_nonneg _)
    have hn_nn : (0 : ℝ) ≤ (C.n : ℝ) := Nat.cast_nonneg _
    nlinarith [C.hα0]
  -- 3. Generic pigeonhole helper to pick a good cluster avoiding a bad set of size ≤ (α/4 + ν/8) L
  have hpigeon : ∀ (Nbrs : Finset V) (BadSet : Finset (Fin C.L)),
      C.α * (C.n : ℝ) ≤ (Nbrs.card : ℝ) →
      (BadSet.card : ℝ) ≤ (C.α / 4 + C.ν / 8) * (C.L : ℝ) →
      ∃ k : Fin C.L, k ∉ BadSet ∧ (C.α / 2) * (C.m' : ℝ) ≤ ((Nbrs ∩ S.avail k).card : ℝ) := by
    intro Nbrs BadSet hNbrs hBadSet
    let GoodSet : Finset (Fin C.L) := Finset.univ \ BadSet
    have hcov : Nbrs ⊆ C.V0 ∪ (BadSet.biUnion C.V') ∪
        ((Finset.univ : Finset (Fin C.L)).biUnion (fun k => S.D k ∪ S.D' (C.σ.symm k))) ∪
        (GoodSet.biUnion (fun k => Nbrs ∩ S.avail k)) := by
      intro v hv
      rcases C.mem_V0_or_V' v with hv0 | ⟨k, hvk⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv0))
      · by_cases hkBad : k ∈ BadSet
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, hkBad, hvk⟩)))
        · by_cases hvdel : v ∈ S.D k ∪ S.D' (C.σ.symm k)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hvdel⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkBad⟩,
               Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hvk, hvdel⟩⟩⟩)
    have hcard_le : Nbrs.card ≤ C.V0.card + (BadSet.biUnion C.V').card +
        ((Finset.univ : Finset (Fin C.L)).biUnion (fun k => S.D k ∪ S.D' (C.σ.symm k))).card +
        (GoodSet.biUnion (fun k => Nbrs ∩ S.avail k)).card := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le
        (C.V0 ∪ (BadSet.biUnion C.V') ∪
          ((Finset.univ : Finset (Fin C.L)).biUnion (fun k => S.D k ∪ S.D' (C.σ.symm k))))
        (GoodSet.biUnion (fun k => Nbrs ∩ S.avail k))
      have h3 := Finset.card_union_le (C.V0 ∪ (BadSet.biUnion C.V'))
        ((Finset.univ : Finset (Fin C.L)).biUnion (fun k => S.D k ∪ S.D' (C.σ.symm k)))
      have h4 := Finset.card_union_le C.V0 (BadSet.biUnion C.V')
      omega
    have hbad_bi : (BadSet.biUnion C.V').card ≤ BadSet.card * C.m' := by
      calc (BadSet.biUnion C.V').card
          ≤ ∑ k ∈ BadSet, (C.V' k).card := Finset.card_biUnion_le
        _ = BadSet.card * C.m' := by simp [C.hV'_card]
    have hdel_bi : ((Finset.univ : Finset (Fin C.L)).biUnion
        (fun k => S.D k ∪ S.D' (C.σ.symm k))).card ≤
        (∑ k : Fin C.L, (S.D k).card) + (∑ k : Fin C.L, (S.D' k).card) := by
      calc ((Finset.univ : Finset (Fin C.L)).biUnion (fun k => S.D k ∪ S.D' (C.σ.symm k))).card
          ≤ ∑ k : Fin C.L, (S.D k ∪ S.D' (C.σ.symm k)).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin C.L, ((S.D k).card + (S.D' (C.σ.symm k)).card) :=
            Finset.sum_le_sum (fun k _ => Finset.card_union_le _ _)
        _ = (∑ k : Fin C.L, (S.D k).card) + (∑ k : Fin C.L, (S.D' (C.σ.symm k)).card) :=
            Finset.sum_add_distrib
        _ = (∑ k : Fin C.L, (S.D k).card) + (∑ k : Fin C.L, (S.D' k).card) := by
            congr 1
            exact Equiv.sum_comp C.σ.symm (fun k => (S.D' k).card)
    have hgood_bi : (GoodSet.biUnion (fun k => Nbrs ∩ S.avail k)).card ≤
        ∑ k ∈ GoodSet, (Nbrs ∩ S.avail k).card := Finset.card_biUnion_le
    have hsum_good : (C.α / 2) * (C.L : ℝ) * (C.m' : ℝ) ≤
        ∑ k ∈ GoodSet, ((Nbrs ∩ S.avail k).card : ℝ) := by
      have hcardR : (Nbrs.card : ℝ) ≤ (C.V0.card : ℝ) + (BadSet.card : ℝ) * (C.m' : ℝ) +
          (((∑ k : Fin C.L, (S.D k).card : ℕ) : ℝ) + ((∑ k : Fin C.L, (S.D' k).card : ℕ) : ℝ)) +
          ∑ k ∈ GoodSet, ((Nbrs ∩ S.avail k).card : ℝ) := by
        have hnat : Nbrs.card ≤ C.V0.card + BadSet.card * C.m' +
            ((∑ k : Fin C.L, (S.D k).card) + (∑ k : Fin C.L, (S.D' k).card)) +
            ∑ k ∈ GoodSet, (Nbrs ∩ S.avail k).card := by omega
        exact_mod_cast hnat
      have hV0_n : (C.V0.card : ℝ) ≤ (C.α / 100) * (C.n : ℝ) := by
        have hεα : 6 * C.ε ≤ C.α / 100 := by linarith [C.hε0, C.h100ε, C.hdα]
        exact le_trans C.V0_card_le (mul_le_mul_of_nonneg_right hεα (Nat.cast_nonneg _))
      have hBad_n : (BadSet.card : ℝ) * (C.m' : ℝ) ≤ (C.α / 4 + C.α / 800) * (C.n : ℝ) := by
        have h1 : (BadSet.card : ℝ) * (C.m' : ℝ) ≤ (C.α / 4 + C.ν / 8) * ((C.L : ℝ) * (C.m' : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hBadSet (le_of_lt C.hm'Rpos)
          linarith
        have h2 : C.α / 4 + C.ν / 8 ≤ C.α / 4 + C.α / 800 := by linarith [C.hν_le_α]
        exact le_trans h1 (mul_le_mul h2 C.Lm'_le_n (by positivity) (by linarith [C.hα0]))
      have hLm' : (C.α / 2) * (C.L : ℝ) * (C.m' : ℝ) ≤ (C.α / 2) * (C.n : ℝ) := by
        have := mul_le_mul_of_nonneg_left C.Lm'_le_n (by linarith [C.hα0] : 0 ≤ C.α / 2)
        linarith
      linarith [hNbrs, hdel_tot]
    by_contra hnone
    push_neg at hnone
    have hlt_all : ∀ k ∈ GoodSet, ((Nbrs ∩ S.avail k).card : ℝ) < (C.α / 2) * (C.m' : ℝ) := by
      intro k hk
      exact hnone k (Finset.mem_sdiff.mp hk).2
    have hGood_ne : GoodSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_good
      have hpos : (0 : ℝ) < (C.α / 2) * (C.L : ℝ) * (C.m' : ℝ) := by
        have := C.hα0; have := C.hLpos; have := C.hm'Rpos; positivity
      linarith
    have hsum_lt : ∑ k ∈ GoodSet, ((Nbrs ∩ S.avail k).card : ℝ) <
        (GoodSet.card : ℝ) * ((C.α / 2) * (C.m' : ℝ)) := by
      calc ∑ k ∈ GoodSet, ((Nbrs ∩ S.avail k).card : ℝ)
          < ∑ _k ∈ GoodSet, ((C.α / 2) * (C.m' : ℝ)) := Finset.sum_lt_sum_of_nonempty hGood_ne hlt_all
        _ = (GoodSet.card : ℝ) * ((C.α / 2) * (C.m' : ℝ)) := by simp
    have hGood_le : (GoodSet.card : ℝ) ≤ (C.L : ℝ) := by
      have : GoodSet.card ≤ C.L := by simpa using Finset.card_le_univ GoodSet
      exact_mod_cast this
    have hprod_le : (GoodSet.card : ℝ) * ((C.α / 2) * (C.m' : ℝ)) ≤
        (C.α / 2) * (C.L : ℝ) * (C.m' : ℝ) := by
      have hnn : (0 : ℝ) ≤ (C.α / 2) * (C.m' : ℝ) := by
        have := C.hα0; have := C.hm'Rpos; positivity
      have := mul_le_mul_of_nonneg_right hGood_le hnn
      linarith
    linarith
  -- 4. Pick `a` and `u ∈ inNbrs G x ∩ S.avail a`
  let Nin : Finset V := Finset.univ.filter (fun u => (u, x) ∈ C.G)
  have hNin_card : Nin.card = dIn C.G x := by
    unfold Nin dIn
    refine Finset.card_bij (fun u _ => (u, x)) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨hu, trivial⟩
    · intro _ _ _ _ h; exact congrArg Prod.fst h
    · intro p hp; simp only [Finset.mem_filter] at hp
      exact ⟨p.1, by simp [← hp.2, hp.1], Prod.ext rfl hp.2.symm⟩
  have hBad1_card : ((Bad_exc_out ∪ S.badBal).card : ℝ) ≤ (C.α / 4 + C.ν / 8) * (C.L : ℝ) := by
    have h1 : ((Bad_exc_out ∪ S.badBal).card : ℝ) ≤ (Bad_exc_out.card : ℝ) + (S.badBal.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad_exc_out S.badBal
    linarith
  obtain ⟨a, ha_notBad, ha_card⟩ := hpigeon Nin (Bad_exc_out ∪ S.badBal)
    (by rw [hNin_card]; exact (C.hdegG x).2) hBad1_card
  have ha_exc : S.c_exc_out a < C.q_exc := by
    have h := fun hm => ha_notBad (Finset.mem_union_left _ hm)
    simp only [Bad_exc_out, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Nat.lt_of_not_le h
  have ha_notBal : a ∉ S.badBal := fun hm => ha_notBad (Finset.mem_union_right _ hm)
  let Uset : Finset V := Nin ∩ S.avail a
  have hUset_ne : Uset.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (Uset.card : ℝ) :=
      lt_of_lt_of_le (by have := C.hα0; have := C.hm'Rpos; positivity) ha_card
    exact_mod_cast hpos)
  have hUset_sub : Uset ⊆ C.V' a := Finset.inter_subset_right.trans Finset.sdiff_subset
  have hsum_u : ∑ u ∈ Uset, incB C.G' (C.V' (C.σ a)) (S.D a) u ≤
      (2 * C.d_pair a * (C.m' : ℝ)) * potB C.G' (C.V' (C.σ a)) (S.D a) :=
    sum_incB_le C.G' (C.V' (C.σ a)) (S.D a) Uset fun b hb => by
      have hmono := pairArcCard_mono_left C.G' hUset_sub b
      exact le_trans (by exact_mod_cast hmono) (C.deg_ub_in a b hb)
  obtain ⟨u, hu_Uset, hu_inc⟩ :=
    exists_min_inc Uset (incB C.G' (C.V' (C.σ a)) (S.D a)) hUset_ne hsum_u
  have huxG : (u, x) ∈ C.G := (Finset.mem_filter.mp (Finset.mem_inter.mp hu_Uset).1).2
  have hu_av : u ∈ S.avail a := (Finset.mem_inter.mp hu_Uset).2
  have hu_V' : u ∈ C.V' a := (Finset.mem_sdiff.mp hu_av).1
  have hu_notD : u ∉ S.D a := fun hm => (Finset.mem_sdiff.mp hu_av).2 (Finset.mem_union_left _ hm)
  have hu_notD' : u ∉ S.D' (C.σ.symm a) := fun hm =>
    (Finset.mem_sdiff.mp hu_av).2 (Finset.mem_union_right _ hm)
  -- 5. Pick `b` and `w ∈ (outNbrs G x ∩ S.avail b) \ {u}`
  let Nout : Finset V := Finset.univ.filter (fun w => (x, w) ∈ C.G)
  have hNout_card : Nout.card = dOut C.G x := by
    unfold Nout dOut
    refine Finset.card_bij (fun w _ => (x, w)) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact ⟨hw, trivial⟩
    · intro _ _ _ _ h; exact congrArg Prod.snd h
    · intro p hp; simp only [Finset.mem_filter] at hp
      exact ⟨p.2, by simp [← hp.2, hp.1], Prod.ext hp.2.symm rfl⟩
  let Bad2 : Finset (Fin C.L) := (Bad_exc_in ∪ S.badBal).image C.σ
  have hBad2_card : (Bad2.card : ℝ) ≤ (C.α / 4 + C.ν / 8) * (C.L : ℝ) := by
    have h1 : Bad2.card = (Bad_exc_in ∪ S.badBal).card :=
      Finset.card_image_of_injective _ C.σ.injective
    have h2 : ((Bad_exc_in ∪ S.badBal).card : ℝ) ≤ (Bad_exc_in.card : ℝ) + (S.badBal.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad_exc_in S.badBal
    rw [h1]; linarith
  obtain ⟨b, hb_notBad, hb_card⟩ := hpigeon Nout Bad2
    (by rw [hNout_card]; exact (C.hdegG x).1) hBad2_card
  let b' : Fin C.L := C.σ.symm b
  have hb'_notBad : b' ∉ Bad_exc_in ∪ S.badBal := fun hm =>
    hb_notBad (Finset.mem_image.mpr ⟨b', hm, Equiv.apply_symm_apply C.σ b⟩)
  have hb'_exc : S.c_exc_in b' < C.q_exc := by
    have h := fun hm => hb'_notBad (Finset.mem_union_left _ hm)
    simp only [Bad_exc_in, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Nat.lt_of_not_le h
  have hb'_notBal : b' ∉ S.badBal := fun hm => hb'_notBad (Finset.mem_union_right _ hm)
  let Wset : Finset V := (Nout ∩ S.avail b) \ {u}
  have hWset_card : (C.α / 4) * (C.m' : ℝ) ≤ (Wset.card : ℝ) := by
    have h1 : ((Nout ∩ S.avail b).card : ℝ) - 1 ≤ (Wset.card : ℝ) := by
      have hnat : (Nout ∩ S.avail b).card ≤ Wset.card + 1 := by
        have hsub : Nout ∩ S.avail b ⊆ Wset ∪ {u} := by
          intro z hz
          by_cases hzu : z = u
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hzu)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, Finset.not_mem_singleton.mpr hzu⟩)
        exact le_trans (Finset.card_le_card hsub) (by simpa using Finset.card_union_le Wset {u})
      have : ((Nout ∩ S.avail b).card : ℝ) ≤ (Wset.card : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hαm' : (1 : ℝ) ≤ (C.α / 4) * (C.m' : ℝ) := by
      have hd_pos : 0 < C.d := C.hd0
      have h100 : 100 ≤ (C.m' : ℝ) * C.d ^ 2 := (div_le_iff₀ (pow_pos hd_pos 2)).mp C.hm'_pot
      have hd_le_α : C.d ^ 2 ≤ C.α / 4 := by
        have : C.d ≤ C.α / 100 := C.hdα
        nlinarith [C.hα0, C.hα1]
      have hmul : C.d ^ 2 * (C.m' : ℝ) ≤ (C.α / 4) * (C.m' : ℝ) :=
        mul_le_mul_of_nonneg_right hd_le_α (le_of_lt C.hm'Rpos)
      linarith
    linarith
  have hWset_ne : Wset.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (Wset.card : ℝ) :=
      lt_of_lt_of_le (by have := C.hα0; have := C.hm'Rpos; positivity) hWset_card
    exact_mod_cast hpos)
  have hWset_sub : Wset ⊆ C.V' (C.σ b') := by
    have : C.σ b' = b := Equiv.apply_symm_apply C.σ b
    rw [this]
    exact Finset.sdiff_subset.trans (Finset.inter_subset_right.trans Finset.sdiff_subset)
  have hsum_w : ∑ w ∈ Wset, incA C.G' (C.V' b') (S.D' b') w ≤
      (2 * C.d_pair b' * (C.m' : ℝ)) * potA C.G' (C.V' b') (S.D' b') :=
    sum_incA_le C.G' (C.V' b') (S.D' b') Wset fun z hz => by
      have hmono := pairArcCard_mono_right C.G' z hWset_sub
      exact le_trans (by exact_mod_cast hmono) (C.deg_ub_out b' z hz)
  obtain ⟨w, hw_Wset, hw_inc⟩ :=
    exists_min_inc Wset (incA C.G' (C.V' b') (S.D' b')) hWset_ne hsum_w
  have hwu_ne : w ≠ u := Finset.not_mem_singleton.mp (Finset.mem_sdiff.mp hw_Wset).2
  have hxwG : (x, w) ∈ C.G :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw_Wset).1).1).2
  have hw_av : w ∈ S.avail b := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw_Wset).1).2
  have hw_V'b : w ∈ C.V' b := (Finset.mem_sdiff.mp hw_av).1
  have hw_V'σb' : w ∈ C.V' (C.σ b') := by simpa [b'] using hw_V'b
  have hw_notDb : w ∉ S.D b := fun hm => (Finset.mem_sdiff.mp hw_av).2 (Finset.mem_union_left _ hm)
  have hw_notD'b' : w ∉ S.D' b' := fun hm =>
    (Finset.mem_sdiff.mp hw_av).2 (Finset.mem_union_right _ hm)
  have hux_ne : u ≠ x := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj a) hx0 hu_V'
  have hxw_ne : x ≠ w := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj b) hx0 hw_V'b
  have hux_notF : (u, x) ∉ S.F := by
    apply arc_not_mem_of_dOut_zero
    have := (hinv.hdeg_V' a u hu_V').1
    simpa [hu_notD] using this
  have hxw_notF : (x, w) ∉ S.F := by
    apply arc_not_mem_of_dOut_zero
    have := (hinv.hdeg_V0 x hx0).1
    simpa [hx_not] using this
  have hxw_notF1 : (x, w) ∉ insert (u, x) S.F := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hux_ne (Prod.mk.inj h).1.symm
    · exact hxw_notF h
  -- 6. Construct intermediate state S1 (after adding u -> x -> w)
  let S1 : State C :=
    { F := insert (x, w) (insert (u, x) S.F)
      D := Function.update S.D a (insert u (S.D a))
      D' := Function.update S.D' b' (insert w (S.D' b'))
      abs := insert x S.abs
      c_exc_out := Function.update S.c_exc_out a (S.c_exc_out a + 1)
      c_exc_in := Function.update S.c_exc_in b' (S.c_exc_in b' + 1)
      c_bal_out := S.c_bal_out
      c_bal_in := S.c_bal_in }
  have hinv1 : S1.CoreInv :=
    { hF_sub := Finset.insert_subset_iff.mpr ⟨hxwG, Finset.insert_subset_iff.mpr ⟨huxG, hinv.hF_sub⟩⟩
      hF_loop := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · exact hxw_ne
        · rcases Finset.mem_insert.mp hp1 with rfl | hp2
          · exact hux_ne
          · exact hinv.hF_loop p hp2
      hF_no_V0_V0 := fun p q hpq hp0 => by
        rcases Finset.mem_insert.mp hpq with h | hpq1
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact Finset.disjoint_right.mp (C.hV0_disj b) hw_V'b
        · rcases Finset.mem_insert.mp hpq1 with h | hpq2
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact absurd hp0 (Finset.disjoint_right.mp (C.hV0_disj a) hu_V')
          · exact hinv.hF_no_V0_V0 p q hpq2 hp0
      habs_sub := Finset.insert_subset_iff.mpr ⟨hx0, hinv.habs_sub⟩
      hD_sub := fun j => by
        dsimp only [S1]
        by_cases hj : j = a
        · subst hj; rw [Function.update_same]; exact Finset.insert_subset_iff.mpr ⟨hu_V', hinv.hD_sub j⟩
        · rw [Function.update_noteq hj]; exact hinv.hD_sub j
      hD'_sub := fun j => by
        dsimp only [S1]
        by_cases hj : j = b'
        · rw [hj, Function.update_same]
          exact Finset.insert_subset_iff.mpr ⟨hw_V'σb', hinv.hD'_sub b'⟩
        · rw [Function.update_noteq hj]; exact hinv.hD'_sub j
      hDD'_disj := fun j => by
        dsimp only [S1]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        by_cases hja : j = a <;> by_cases hjb : C.σ.symm j = b'
        · rw [hja, Function.update_same] at hz1
          rw [hjb, Function.update_same] at hz2
          rcases Finset.mem_insert.mp hz1 with rfl | hzD <;>
          rcases Finset.mem_insert.mp hz2 with rfl | hzD'
          · exact hwu_ne rfl
          · exact hu_notD' (by rw [← hja, hjb]; exact hzD')
          · have hba : b = a := by
              have : C.σ b' = j := by rw [← hjb, Equiv.apply_symm_apply]
              simpa [b', hja] using this
            exact hw_notDb (hba ▸ hzD)
          · exact Finset.disjoint_left.mp (hinv.hDD'_disj a) hzD (by rw [← hja, hjb]; exact hzD')
        · rw [hja, Function.update_same] at hz1
          rw [Function.update_noteq hjb] at hz2
          rcases Finset.mem_insert.mp hz1 with rfl | hzD
          · exact hu_notD' (hja ▸ hz2)
          · exact Finset.disjoint_left.mp (hinv.hDD'_disj a) hzD (hja ▸ hz2)
        · rw [Function.update_noteq hja] at hz1
          rw [hjb, Function.update_same] at hz2
          have hjb_eq : j = b := by
            have : C.σ b' = j := by rw [← hjb, Equiv.apply_symm_apply]
            simpa [b'] using this.symm
          rcases Finset.mem_insert.mp hz2 with rfl | hzD'
          · exact hw_notDb (hjb_eq ▸ hz1)
          · exact Finset.disjoint_left.mp (hinv.hDD'_disj b) (hjb_eq ▸ hz1) hzD'
        · rw [Function.update_noteq hja] at hz1
          rw [Function.update_noteq hjb] at hz2
          exact Finset.disjoint_left.mp (hinv.hDD'_disj j) hz1 hz2
      hD_card := fun j => by
        dsimp only [S1]
        by_cases hj : j = a
        · rw [hj, Function.update_same, Function.update_same, Finset.card_insert_of_not_mem hu_notD,
            hinv.hD_card a]; omega
        · rw [Function.update_noteq hj, Function.update_noteq hj]; exact hinv.hD_card j
      hD'_card := fun j => by
        dsimp only [S1]
        by_cases hj : j = b'
        · rw [hj, Function.update_same, Function.update_same, Finset.card_insert_of_not_mem hw_notD'b',
            hinv.hD'_card b']; omega
        · rw [Function.update_noteq hj, Function.update_noteq hj]; exact hinv.hD'_card j
      h_exc_out_le := fun j => by
        dsimp only [S1]
        by_cases hj : j = a
        · subst hj; rw [Function.update_same]; omega
        · rw [Function.update_noteq hj]; exact hinv.h_exc_out_le j
      h_exc_in_le := fun j => by
        dsimp only [S1]
        by_cases hj : j = b'
        · subst hj; rw [Function.update_same]; omega
        · rw [Function.update_noteq hj]; exact hinv.h_exc_in_le j
      h_bal_out_le := hinv.h_bal_out_le
      h_bal_in_le := hinv.h_bal_in_le
      hdeg_V0 := fun z hz0 => by
        dsimp only [S1]
        rw [dOut_insert_arc _ x w z hxw_notF1, dOut_insert_arc _ u x z hux_notF,
            dIn_insert_arc _ x w z hxw_notF1, dIn_insert_arc _ u x z hux_notF]
        have hzu : z ≠ u := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj a) hz0 hu_V'
        have hzw : z ≠ w := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj b) hz0 hw_V'b
        have h0 := hinv.hdeg_V0 z hz0
        by_cases hzx : z = x
        · subst hzx; simp [hzu, hzw, hx_not] at h0 ⊢; exact h0
        · simp [hzu, hzw, hzx] at h0 ⊢; exact h0
      hdeg_V' := fun j z hz => by
        dsimp only [S1]
        rw [dOut_insert_arc _ x w z hxw_notF1, dOut_insert_arc _ u x z hux_notF,
            dIn_insert_arc _ x w z hxw_notF1, dIn_insert_arc _ u x z hux_notF]
        have hzx : z ≠ x := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV0_disj j) hx0 hz
        have h0 := hinv.hdeg_V' j z hz
        constructor
        · by_cases hja : j = a
          · subst hja; rw [Function.update_same]
            by_cases hzu : z = u
            · subst hzu; simp [hzx, hu_notD] at h0 ⊢; exact h0.1
            · simp [hzx, hzu] at h0 ⊢; exact h0.1
          · rw [Function.update_noteq hja]
            have hzu : z ≠ u := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV'_disj hja) hz hu_V'
            simp [hzx, hzu, h0.1]
        · by_cases hjb : C.σ.symm j = b'
          · rw [hjb, Function.update_same]
            by_cases hzw : z = w
            · subst hzw; rw [hjb] at h0; simp [hzx, hw_notD'b'] at h0 ⊢; exact h0.2
            · rw [hjb] at h0; simp [hzx, hzw] at h0 ⊢; exact h0.2
          · rw [Function.update_noteq hjb]
            have hjb_ne : j ≠ b := fun h => hjb (by rw [h])
            have hzw : z ≠ w := fun h => by subst h; exact Finset.disjoint_left.mp (C.hV'_disj hjb_ne) hz hw_V'b
            simp [hzx, hzw, h0.2]
      hpotA := fun j => by
        dsimp only [S1]
        by_cases hj : j = b'
        · rw [hj, Function.update_same, Function.update_same, potA_insert C.G' (C.V' b') (S.D' b') hw_notD'b']
          have hW_pos : (0 : ℝ) < (Wset.card : ℝ) := lt_of_lt_of_le (by have := C.hα0; have := C.hm'Rpos; positivity) hWset_card
          have hcoeff : (2 * C.d_pair b' * (C.m' : ℝ)) / (Wset.card : ℝ) ≤ (8 / C.α) * C.d_pair b' := by
            rw [div_le_iff₀ hW_pos]
            have hp0 : 0 ≤ C.d_pair b' := le_of_lt (lt_of_lt_of_le C.hd0 (C.hd_bounds b').1)
            have h1 : (8 / C.α) * C.d_pair b' * ((C.α / 4) * (C.m' : ℝ)) = 2 * C.d_pair b' * (C.m' : ℝ) := by
              have hαne : C.α ≠ 0 := ne_of_gt C.hα0; field_simp; ring
            have h2 := mul_le_mul_of_nonneg_left hWset_card (by have := C.hα0; positivity : 0 ≤ (8 / C.α) * C.d_pair b')
            linarith
          have hpot_nn : 0 ≤ potA C.G' (C.V' b') (S.D' b') := Finset.sum_nonneg (fun _ _ => by positivity)
          have hinc_le : incA C.G' (C.V' b') (S.D' b') w ≤
              ((8 / C.α) * C.d_pair b') * potA C.G' (C.V' b') (S.D' b') := by
            have h1 : ((2 * C.d_pair b' * (C.m' : ℝ)) * potA C.G' (C.V' b') (S.D' b')) / (Wset.card : ℝ) =
                ((2 * C.d_pair b' * (C.m' : ℝ)) / (Wset.card : ℝ)) * potA C.G' (C.V' b') (S.D' b') := by ring
            rw [h1] at hw_inc
            exact le_trans hw_inc (mul_le_mul_of_nonneg_right hcoeff hpot_nn)
          have hstep : potA C.G' (C.V' b') (S.D' b') + incA C.G' (C.V' b') (S.D' b') w ≤
              Real.exp ((8 / C.α) * C.d_pair b') * potA C.G' (C.V' b') (S.D' b') := by
            calc potA C.G' (C.V' b') (S.D' b') + incA C.G' (C.V' b') (S.D' b') w
                ≤ (1 + (8 / C.α) * C.d_pair b') * potA C.G' (C.V' b') (S.D' b') := by linarith
              _ ≤ Real.exp ((8 / C.α) * C.d_pair b') * potA C.G' (C.V' b') (S.D' b') :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((8 / C.α) * C.d_pair b')]) hpot_nn
          calc potA C.G' (C.V' b') (S.D' b') + incA C.G' (C.V' b') (S.D' b') w
              ≤ Real.exp ((8 / C.α) * C.d_pair b') * potA C.G' (C.V' b') (S.D' b') := hstep
            _ ≤ Real.exp ((8 / C.α) * C.d_pair b') *
                ((C.m' : ℝ) * Real.exp ((8 * (S.c_exc_in b' : ℝ) / C.α + 8 * (S.c_bal_in b' : ℝ)) * C.d_pair b')) :=
                mul_le_mul_of_nonneg_left (hinv.hpotA b') (le_of_lt (Real.exp_pos _))
            _ = (C.m' : ℝ) * Real.exp ((8 * ((S.c_exc_in b' + 1 : ℕ) : ℝ) / C.α +
                  8 * (S.c_bal_in b' : ℝ)) * C.d_pair b') := by
                push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        · rw [Function.update_noteq hj, Function.update_noteq hj]; exact hinv.hpotA j
      hpotB := fun j => by
        dsimp only [S1]
        by_cases hj : j = a
        · subst hj
          rw [Function.update_same, Function.update_same, potB_insert C.G' (C.V' (C.σ j)) (S.D j) hu_notD]
          have hU_pos : (0 : ℝ) < (Uset.card : ℝ) := lt_of_lt_of_le (by have := C.hα0; have := C.hm'Rpos; positivity) ha_card
          have hcoeff : (2 * C.d_pair j * (C.m' : ℝ)) / (Uset.card : ℝ) ≤ (8 / C.α) * C.d_pair j := by
            rw [div_le_iff₀ hU_pos]
            have hp0 : 0 ≤ C.d_pair j := le_of_lt (lt_of_lt_of_le C.hd0 (C.hd_bounds j).1)
            have h1 : (8 / C.α) * C.d_pair j * ((C.α / 2) * (C.m' : ℝ)) = 4 * C.d_pair j * (C.m' : ℝ) := by
              have hαne : C.α ≠ 0 := ne_of_gt C.hα0; field_simp; ring
            have h2 := mul_le_mul_of_nonneg_left ha_card (by have := C.hα0; positivity : 0 ≤ (8 / C.α) * C.d_pair j)
            nlinarith [C.hm'Rpos]
          have hpot_nn : 0 ≤ potB C.G' (C.V' (C.σ j)) (S.D j) := Finset.sum_nonneg (fun _ _ => by positivity)
          have hinc_le : incB C.G' (C.V' (C.σ j)) (S.D j) u ≤
              ((8 / C.α) * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := by
            have h1 : ((2 * C.d_pair j * (C.m' : ℝ)) * potB C.G' (C.V' (C.σ j)) (S.D j)) / (Uset.card : ℝ) =
                ((2 * C.d_pair j * (C.m' : ℝ)) / (Uset.card : ℝ)) * potB C.G' (C.V' (C.σ j)) (S.D j) := by ring
            rw [h1] at hu_inc
            exact le_trans hu_inc (mul_le_mul_of_nonneg_right hcoeff hpot_nn)
          have hstep : potB C.G' (C.V' (C.σ j)) (S.D j) + incB C.G' (C.V' (C.σ j)) (S.D j) u ≤
              Real.exp ((8 / C.α) * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := by
            calc potB C.G' (C.V' (C.σ j)) (S.D j) + incB C.G' (C.V' (C.σ j)) (S.D j) u
                ≤ (1 + (8 / C.α) * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := by linarith
              _ ≤ Real.exp ((8 / C.α) * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((8 / C.α) * C.d_pair j)]) hpot_nn
          calc potB C.G' (C.V' (C.σ j)) (S.D j) + incB C.G' (C.V' (C.σ j)) (S.D j) u
              ≤ Real.exp ((8 / C.α) * C.d_pair j) * potB C.G' (C.V' (C.σ j)) (S.D j) := hstep
            _ ≤ Real.exp ((8 / C.α) * C.d_pair j) *
                ((C.m' : ℝ) * Real.exp ((8 * (S.c_exc_out j : ℝ) / C.α + 8 * (S.c_bal_out j : ℝ)) * C.d_pair j)) :=
                mul_le_mul_of_nonneg_left (hinv.hpotB j) (le_of_lt (Real.exp_pos _))
            _ = (C.m' : ℝ) * Real.exp ((8 * ((S.c_exc_out j + 1 : ℕ) : ℝ) / C.α +
                  8 * (S.c_bal_out j : ℝ)) * C.d_pair j) := by
                push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        · rw [Function.update_noteq hj, Function.update_noteq hj]; exact hinv.hpotB j }
  -- 7. Restore balance via a short right-shifted walk from `b'` to `a` avoiding `S.badBal`
  obtain ⟨w_bal, hw_nd, hw_h, hw_l, hw_len, hw_good, hw_ch⟩ :=
    exists_right_shifted_walk C.hα0 C.hν0 C.hντ C.h100τ C.hL2 C.R C.hRexp C.hRdeg C.σ
      S.badBal hBad_bal b' a hb'_notBal ha_notBal
  have hlt_O1 : ∀ z ∈ w_bal.dropLast, S1.c_bal_out z < C.q_bal := fun z hz => by
    have hz_good := hw_good z (List.dropLast_subset _ hz)
    simp only [badBal, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hz_good
    exact hz_good.1
  have hlt_I1 : ∀ z ∈ w_bal.tail, S1.c_bal_in z < C.q_bal := fun z hz => by
    have hz_good := hw_good z (List.mem_of_mem_tail hz)
    simp only [badBal, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hz_good
    exact hz_good.2
  obtain ⟨S2, hinv2, hF2, hD2, hD'2, habs2, hexcO2, hexcI2, hsumO2, hsumI2, hdiff2, _⟩ :=
    add_balancing_walk w_bal S1 b' a hinv1 hw_nd hw_h hw_l hw_ch hlt_O1 hlt_I1
  have hbal2 : S2.Balanced := fun k => by
    have hDk1 : ((S1.D k).card : ℤ) = ((S.D k).card : ℤ) + (if k = a then 1 else 0) := by
      dsimp only [S1]
      by_cases hka : k = a
      · subst hka; rw [Function.update_same, Finset.card_insert_of_not_mem hu_notD]; simp
      · rw [Function.update_noteq hka]; simp [hka]
    have hD'k1 : ((S1.D' k).card : ℤ) = ((S.D' k).card : ℤ) + (if k = b' then 1 else 0) := by
      dsimp only [S1]
      by_cases hkb : k = b'
      · subst hkb; rw [Function.update_same, Finset.card_insert_of_not_mem hw_notD'b']; simp
      · rw [Function.update_noteq hkb]; simp [hkb]
    have h0 : ((S.D k).card : ℤ) = ((S.D' k).card : ℤ) := by exact_mod_cast hbal k
    have hd := hdiff2 k
    have hsub0 : ((S2.D k).card : ℤ) - ((S2.D' k).card : ℤ) = 0 := by
      linarith only [hDk1, hD'k1, h0, hd]
    exact Int.ofNat.inj (sub_eq_zero.mp hsub0)
  have hsum_upd : ∀ (f : Fin C.L → ℕ) (i : Fin C.L),
      (∑ k : Fin C.L, Function.update f i (f i + 1) k) = (∑ k : Fin C.L, f k) + 1 := by
    intro f i
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    omega
  have habs_card : S2.abs.card = S.abs.card + 1 := by
    rw [habs2]; exact Finset.card_insert_of_not_mem hx_not
  have hF_sub : S.F ⊆ S2.F :=
    ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans hF2
  have hD_sub : ∀ k, S.D k ⊆ S2.D k := fun k => by
    refine Finset.Subset.trans ?_ (hD2 k)
    dsimp only [S1]
    by_cases hka : k = a
    · subst hka; rw [Function.update_same]; exact Finset.subset_insert _ _
    · rw [Function.update_noteq hka]
  have hD'_sub : ∀ k, S.D' k ⊆ S2.D' k := fun k => by
    refine Finset.Subset.trans ?_ (hD'2 k)
    dsimp only [S1]
    by_cases hkb : k = b'
    · subst hkb; rw [Function.update_same]; exact Finset.subset_insert _ _
    · rw [Function.update_noteq hkb]
  have hw_len' : w_bal.length - 1 ≤ C.K := by unfold Ctx.K; omega
  refine ⟨S2, hinv2, hbal2, hF_sub, hD_sub, hD'_sub, habs2, ?_, ?_, ?_, ?_⟩
  · rw [hexcO2, habs_card]; dsimp only [S1]; rw [hsum_upd, hsum_exc_out]
  · rw [hexcI2, habs_card]; dsimp only [S1]; rw [hsum_upd, hsum_exc_in]
  · rw [hsumO2, habs_card]; dsimp only [S1]
    have : 2 * C.L * C.K + (S.abs.card + 1) * C.K = 2 * C.L * C.K + S.abs.card * C.K + C.K := by ring
    omega
  · rw [hsumI2, habs_card]; dsimp only [S1]
    have : 2 * C.L * C.K + (S.abs.card + 1) * C.K = 2 * C.L * C.K + S.abs.card * C.K + C.K := by ring
    omega

/-- Phase 2 (Absorption): absorb every vertex of `C.V0` starting from the Phase-1 state. -/
lemma absorb_all_V0 (C : Ctx V) :
    ∃ S : State C,
      S.CoreInv ∧
      S.Balanced ∧
      S.abs = C.V0 ∧
      (∀ i : Fin C.L,
        ∃ w : List (Fin C.L),
          w.head? = some ⟨0, C.hLpos⟩ ∧
          w.getLast? = some i ∧
          w.Chain' (fun c k => ∃ u ∈ S.D c, ∃ v ∈ S.D' k, (u, v) ∈ S.F)) := by
  obtain ⟨S0, hinv0, hbal0, habs0, hexcO0, hexcI0, hsumO0, hsumI0, hconn0⟩ :=
    add_connectivity_phase C
  have hloop : ∀ (T : Finset V), T ⊆ C.V0 →
      ∃ S : State C,
        S.CoreInv ∧
        S.Balanced ∧
        S0.F ⊆ S.F ∧
        (∀ k, S0.D k ⊆ S.D k) ∧
        (∀ k, S0.D' k ⊆ S.D' k) ∧
        S.abs = T ∧
        (∑ k : Fin C.L, S.c_exc_out k) = S.abs.card ∧
        (∑ k : Fin C.L, S.c_exc_in k) = S.abs.card ∧
        (∑ k : Fin C.L, S.c_bal_out k) ≤ 2 * C.L * C.K + S.abs.card * C.K ∧
        (∑ k : Fin C.L, S.c_bal_in k) ≤ 2 * C.L * C.K + S.abs.card * C.K := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨S0, hinv0, hbal0, Finset.Subset.rfl, fun _ => Finset.Subset.rfl,
        fun _ => Finset.Subset.rfl, habs0, ?_, ?_, ?_, ?_⟩
      · rw [hexcO0, habs0]; simp
      · rw [hexcI0, habs0]; simp
      · rw [habs0]; simpa using hsumO0
      · rw [habs0]; simpa using hsumI0
    | @insert x T' hxT' ih =>
      intro hsub
      have hx0 : x ∈ C.V0 := hsub (Finset.mem_insert_self _ _)
      have hT'_sub : T' ⊆ C.V0 := (Finset.subset_insert _ _).trans hsub
      obtain ⟨S, hinv, hbal, hFS, hDS, hD'S, habsS, hexcOS, hexcIS, hbalOS, hbalIS⟩ := ih hT'_sub
      have hx_not : x ∉ S.abs := by rw [habsS]; exact hxT'
      obtain ⟨S', hinv', hbal', hF', hD', hD'', habs', hexcO', hexcI', hbalO', hbalI'⟩ :=
        S.absorb_one_exc hinv hbal hexcOS hexcIS hbalOS hbalIS x hx0 hx_not
      exact ⟨S', hinv', hbal', hFS.trans hF', fun k => (hDS k).trans (hD' k),
        fun k => (hD'S k).trans (hD'' k), by rw [habs', habsS],
        hexcO', hexcI', hbalO', hbalI'⟩
  obtain ⟨S, hinv, hbal, hFS, hDS, hD'S, habs, _, _, _, _⟩ := hloop C.V0 Finset.Subset.rfl
  refine ⟨S, hinv, hbal, habs, fun i => ?_⟩
  obtain ⟨w, wh, wl, wch⟩ := hconn0 i
  refine ⟨w, wh, wl, chain'_mono ?_ wch⟩
  intro c k ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hDS c hu, v, hD'S k hv, hFS huv⟩

set_option maxHeartbeats 400000 in
/-- Main output theorem of `PathAbsorb`: constructs `F_path`, `A`, `B` satisfying all
properties required by `Main.lean` to glue with `RegularHallMatchingStatement`. -/
theorem build_path_absorb_and_balance (C : Ctx V)
    (hreg_P : ∀ i : Fin C.L, IsEpsRegular C.ε C.G' (C.P.cl i) (C.P.cl (C.σ i))) :
    ∃ (F_path : Finset (V × V)) (A B : Fin C.L → Finset V),
      F_path ⊆ C.G ∧
      IsLooplessDigraph F_path ∧
      (∀ i : Fin C.L, A i ⊆ C.V' i) ∧
      (∀ i : Fin C.L, B i ⊆ C.V' (C.σ i)) ∧
      (∀ i : Fin C.L, C.m0 ≤ (A i).card ∧ (A i).card = (B i).card) ∧
      (∀ i : Fin C.L, IsSuperregular C.ε_out (C.d_pair i) C.G' (A i) (B i)) ∧
      (∀ i : Fin C.L,
        IsEpsRegular (2 * C.ε) C.G' (A i) (B i) ∧
        C.d_pair i / 2 ≤ pairDensity C.G' (A i) (B i)) ∧
      (∀ i : Fin C.L,
        (∀ a ∈ A i, (C.d_pair i / 4) * ((B i).card : ℝ) ≤ (pairArcCard C.G' {a} (B i) : ℝ)) ∧
        (∀ b ∈ B i, (C.d_pair i / 4) * ((A i).card : ℝ) ≤ (pairArcCard C.G' (A i) {b} : ℝ))) ∧
      (∀ v : V, dOut F_path v = if (∃ i : Fin C.L, v ∈ A i) then 0 else 1) ∧
      (∀ v : V, dIn F_path v = if (∃ i : Fin C.L, v ∈ B i) then 0 else 1) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
        (∀ u v : V, (u, v) ∈ F_path → (u ∈ U ↔ v ∈ U)) →
        (∀ i : Fin C.L, (A i ∩ U).Nonempty → (A i \ U).Nonempty → False) →
        (∀ i : Fin C.L, ∀ a ∈ A i, ∀ b ∈ B i, a ∈ U ↔ b ∈ U) →
        False) := by
  obtain ⟨S, hinv, hbal, habs, hconn⟩ := absorb_all_V0 C
  let A : Fin C.L → Finset V := fun i => C.V' i \ S.D i
  let B : Fin C.L → Finset V := fun i => C.V' (C.σ i) \ S.D' i
  have hA_sub : ∀ i, A i ⊆ C.V' i := fun _ => Finset.sdiff_subset
  have hB_sub : ∀ i, B i ⊆ C.V' (C.σ i) := fun _ => Finset.sdiff_subset
  have hA_del : ∀ i, C.V' i \ A i = S.D i := fun i => Finset.sdiff_sdiff_eq_self (hinv.hD_sub i)
  have hB_del : ∀ i, C.V' (C.σ i) \ B i = S.D' i := fun i =>
    Finset.sdiff_sdiff_eq_self (hinv.hD'_sub i)
  let δ : ℝ := 4001 * C.ε / C.ν ^ 2
  have hδ0 : 0 ≤ δ := by have := C.hε0; have := C.hν0; positivity
  have hD_le_δ : ∀ i, ((S.D i).card : ℝ) ≤ δ * (C.m' : ℝ) := fun i => by
    have h1 : (S.D i).card ≤ C.q_exc + C.q_bal := by
      rw [hinv.hD_card i]; exact Nat.add_le_add (hinv.h_exc_out_le i) (hinv.h_bal_out_le i)
    exact le_trans (by exact_mod_cast h1) C.q_total_le
  have hD'_le_δ : ∀ i, ((S.D' i).card : ℝ) ≤ δ * (C.m' : ℝ) := fun i => by
    have h1 : (S.D' i).card ≤ C.q_exc + C.q_bal := by
      rw [hinv.hD'_card i]; exact Nat.add_le_add (hinv.h_exc_in_le i) (hinv.h_bal_in_le i)
    exact le_trans (by exact_mod_cast h1) C.q_total_le
  have hA_card_eq : ∀ i, (A i).card + (S.D i).card = C.m' := fun i => by
    rw [← C.hV'_card i]; exact Finset.card_sdiff_add_card_eq_card (hinv.hD_sub i)
  have hB_card_eq : ∀ i, (B i).card + (S.D' i).card = C.m' := fun i => by
    rw [← C.hV'_card (C.σ i)]; exact Finset.card_sdiff_add_card_eq_card (hinv.hD'_sub i)
  have hAB_eq : ∀ i, (A i).card = (B i).card := fun i => by
    have h1 := hA_card_eq i
    have h2 := hB_card_eq i
    have h3 := hbal i
    omega
  have hA_ge_half : ∀ i, (C.m' : ℝ) / 2 ≤ ((A i).card : ℝ) := fun i => by
    have h1 : ((A i).card : ℝ) + ((S.D i).card : ℝ) = (C.m' : ℝ) := by exact_mod_cast hA_card_eq i
    have h2 : (S.D i).card ≤ C.q_exc + C.q_bal := by
      rw [hinv.hD_card i]; exact Nat.add_le_add (hinv.h_exc_out_le i) (hinv.h_bal_out_le i)
    have h3 : ((S.D i).card : ℝ) ≤ (C.m' : ℝ) / 8 :=
      le_trans (by exact_mod_cast h2) C.q_total_le_eighth
    linarith
  have hA_ge_m0 : ∀ i, C.m0 ≤ (A i).card := fun i => by
    have h1 := hA_ge_half i
    have h2 : (C.m0 : ℝ) ≤ (C.m' : ℝ) / 2 := by
      have : (2 * C.m0 : ℝ) ≤ (C.m' : ℝ) := by exact_mod_cast C.hm'_m0
      linarith
    exact_mod_cast le_trans h2 h1
  -- Superregularity of (A i, B i)
  have h100ε_out : 100 * C.ε ≤ C.ε_out := by
    have hν2 : C.ν ^ 2 ≤ 1 := by nlinarith [C.hν0, C.hν_lt_1]
    have hε2 : C.ε_out ^ 2 ≤ C.ε_out := by nlinarith [C.hεout0, C.hεout1]
    nlinarith [C.h1e6, C.hε0]
  have hSR_AB : ∀ i, IsSuperregular C.ε_out (C.d_pair i) C.G' (A i) (B i) := fun i =>
    isSuperregular_of_subset C.hε0 C.hεout0 C.hεout1
      (le_of_lt (lt_of_lt_of_le C.hd0 (C.hd_bounds i).1)) (C.hd_bounds i).2
      h100ε_out hδ0 (by linarith [C.delta_le_epsout])
      C.G' (C.V' i) (C.V' (C.σ i)) (A i) (B i) C.hm'pos (C.hV'_card i) (C.hV'_card (C.σ i))
      (C.hSR i) (hA_sub i) (hB_sub i)
      (by rw [hA_del i]; exact hD_le_δ i) (by rw [hB_del i]; exact hD'_le_δ i)
  -- (2ε)-regularity and density ≥ d_pair i / 2
  have hreg_AB : ∀ i, IsEpsRegular (2 * C.ε) C.G' (A i) (B i) ∧
      C.d_pair i / 2 ≤ pairDensity C.G' (A i) (B i) := fun i => by
    have hP_card : ∀ j, (C.P.cl j).card = C.m := fun j => C.P.hcard j
    have hA_half_P : ((C.P.cl i).card : ℝ) / 2 ≤ ((A i).card : ℝ) := by
      rw [hP_card i]
      have h1 : (1 - 5 * C.ε) * (C.m : ℝ) ≤ (C.m' : ℝ) := C.hm'_lo
      have h2 : ((A i).card : ℝ) + ((S.D i).card : ℝ) = (C.m' : ℝ) := by exact_mod_cast hA_card_eq i
      have h3 : ((S.D i).card : ℝ) ≤ (C.m' : ℝ) / 8 := by
        have hnat : (S.D i).card ≤ C.q_exc + C.q_bal := by
          rw [hinv.hD_card i]; exact Nat.add_le_add (hinv.h_exc_out_le i) (hinv.h_bal_out_le i)
        exact le_trans (by exact_mod_cast hnat) C.q_total_le_eighth
      have h4 : (C.m : ℝ) / 2 ≤ (7 / 8 : ℝ) * ((1 - 5 * C.ε) * (C.m : ℝ)) := by
        nlinarith [C.hε_le_1e2, C.hmRpos]
      linarith
    have hB_half_P : ((C.P.cl (C.σ i)).card : ℝ) / 2 ≤ ((B i).card : ℝ) := by
      rw [hP_card (C.σ i), ← hAB_eq i]
      simpa [hP_card i] using hA_half_P
    refine ⟨isEpsRegular_two_eps_of_subset C.hε0 (by linarith [C.hε_le_1e2])
      C.G' (C.P.cl i) (C.P.cl (C.σ i)) (A i) (B i) (hreg_P i)
      ((hA_sub i).trans (C.hV'_sub i)) ((hB_sub i).trans (C.hV'_sub (C.σ i)))
      hA_half_P hB_half_P, ?_⟩
    -- density ≥ d_pair i / 2 from (10ε, d_pair i)-superregularity of (V' i, V' (σ i))
    have h10ε_half : 10 * C.ε * ((C.V' i).card : ℝ) ≤ ((A i).card : ℝ) := by
      rw [C.hV'_card i]
      have h1 : 10 * C.ε ≤ 1 / 2 := by linarith [C.hε_le_1e2]
      linarith [mul_le_mul_of_nonneg_right h1 (le_of_lt C.hm'Rpos), hA_ge_half i]
    have h10ε_halfB : 10 * C.ε * ((C.V' (C.σ i)).card : ℝ) ≤ ((B i).card : ℝ) := by
      rw [C.hV'_card (C.σ i), ← hAB_eq i]
      have h1 : 10 * C.ε ≤ 1 / 2 := by linarith [C.hε_le_1e2]
      linarith [mul_le_mul_of_nonneg_right h1 (le_of_lt C.hm'Rpos), hA_ge_half i]
    have hregV' := (C.hSR i).1.1 (A i) (B i) (hA_sub i) (hB_sub i) h10ε_half h10ε_halfB
    have hdensV' := (C.hSR i).1.2
    rw [abs_le] at hregV' hdensV'
    have h20ε : 20 * C.ε ≤ C.d_pair i / 2 := by linarith [C.h100ε, (C.hd_bounds i).1]
    linarith
  -- Min-degree in (A i, B i) from exponential potential bounds
  have hexp_coeff : 8 * (C.q_exc : ℝ) / C.α + 8 * (C.q_bal : ℝ) ≤ 0.04 * (C.m' : ℝ) := by
    have h1 : 8 * (C.q_exc : ℝ) / C.α ≤ (800 * C.ε / C.α ^ 2) * (C.m' : ℝ) := by
      have h := mul_le_mul_of_nonneg_left C.q_exc_le (by norm_num : (0 : ℝ) ≤ 8)
      have hdiv := div_le_div_of_nonneg_right h (le_of_lt C.hα0)
      have hring : 8 * ((100 * C.ε / C.α) * (C.m' : ℝ)) / C.α = (800 * C.ε / C.α ^ 2) * (C.m' : ℝ) := by ring
      linarith
    have h2 : 8 * (C.q_bal : ℝ) ≤ (32000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by
      have hring : 8 * ((4000 * C.ε / C.ν ^ 2) * (C.m' : ℝ)) = (32000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by ring
      linarith [C.q_bal_le]
    have h3 : 800 * C.ε / C.α ^ 2 ≤ 800 * C.ε / C.ν ^ 2 := by
      have hν2_le : C.ν ^ 2 ≤ C.α ^ 2 := by nlinarith [C.hν_le_α, C.hν0, C.hα0]
      exact div_le_div_of_nonneg_left (by linarith [C.hε0]) (pow_pos C.hν0 2) hν2_le
    have h4 : 32800 * C.ε / C.ν ^ 2 ≤ 0.04 := by
      rw [div_le_iff₀ (pow_pos C.hν0 2)]
      have hεout2 : C.ε_out ^ 2 ≤ 1 := by nlinarith [C.hεout0, C.hεout1]
      nlinarith [C.h1e6, pow_pos C.hν0 2]
    have h5 := mul_le_mul_of_nonneg_right h3 (le_of_lt C.hm'Rpos)
    have h6 := mul_le_mul_of_nonneg_right h4 (le_of_lt C.hm'Rpos)
    have hsum_r : (800 * C.ε / C.ν ^ 2) * (C.m' : ℝ) + (32000 * C.ε / C.ν ^ 2) * (C.m' : ℝ) =
        (32800 * C.ε / C.ν ^ 2) * (C.m' : ℝ) := by ring
    linarith
  have hmindeg_AB : ∀ i : Fin C.L,
      (∀ a ∈ A i, (C.d_pair i / 4) * ((B i).card : ℝ) ≤ (pairArcCard C.G' {a} (B i) : ℝ)) ∧
      (∀ b ∈ B i, (C.d_pair i / 4) * ((A i).card : ℝ) ≤ (pairArcCard C.G' (A i) {b} : ℝ)) := by
    intro i
    have hp0 : 0 < C.d_pair i := lt_of_lt_of_le C.hd0 (C.hd_bounds i).1
    have hm'_p : 100 / (C.d_pair i) ^ 2 ≤ (C.m' : ℝ) := by
      have hd2 : C.d ^ 2 ≤ (C.d_pair i) ^ 2 := by nlinarith [C.hd0, (C.hd_bounds i).1]
      exact le_trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos C.hd0 2) hd2) C.hm'_pot
    constructor
    · intro a ha
      have hpotA_bound : potA C.G' (C.V' i) (S.D' i) ≤
          ((C.V' i).card : ℝ) * Real.exp (0.04 * C.d_pair i * ((C.V' i).card : ℝ)) := by
        rw [C.hV'_card i]
        refine le_trans (hinv.hpotA i) ?_
        apply mul_le_mul_of_nonneg_left _ (le_of_lt C.hm'Rpos)
        apply Real.exp_le_exp.mpr
        have h1 : 8 * (S.c_exc_in i : ℝ) / C.α + 8 * (S.c_bal_in i : ℝ) ≤
            8 * (C.q_exc : ℝ) / C.α + 8 * (C.q_bal : ℝ) := by
          have hc1 : (S.c_exc_in i : ℝ) ≤ (C.q_exc : ℝ) := by exact_mod_cast hinv.h_exc_in_le i
          have hc2 : (S.c_bal_in i : ℝ) ≤ (C.q_bal : ℝ) := by exact_mod_cast hinv.h_bal_in_le i
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ 8)) (le_of_lt C.hα0)
          linarith
        nlinarith [le_trans h1 hexp_coeff, hp0]
      have hdel_lt : (pairArcCard C.G' {a} (S.D' i) : ℝ) < C.d_pair i * (C.m' : ℝ) / 2 := by
        have := deg_lb_of_potA_bound C.G' (C.V' i) (S.D' i) hp0 (by rwa [C.hV'_card i]) hpotA_bound a (hA_sub i ha)
        rwa [C.hV'_card i] at this
      have hSR_a := (C.hSR i).2.1 a (hA_sub i ha)
      rw [C.hV'_card (C.σ i), abs_le] at hSR_a
      have hsplit : pairArcCard C.G' {a} (B i) + pairArcCard C.G' {a} (S.D' i) =
          pairArcCard C.G' {a} (C.V' (C.σ i)) :=
        pairArcCard_sdiff_right C.G' a (C.V' (C.σ i)) (S.D' i) (hinv.hD'_sub i)
      have hsplitR : (pairArcCard C.G' {a} (B i) : ℝ) + (pairArcCard C.G' {a} (S.D' i) : ℝ) =
          (pairArcCard C.G' {a} (C.V' (C.σ i)) : ℝ) := by exact_mod_cast hsplit
      have hB_le : ((B i).card : ℝ) ≤ (C.m' : ℝ) := by
        rw [← C.hV'_card (C.σ i)]; exact_mod_cast Finset.card_le_card (hB_sub i)
      have h10ε : 10 * C.ε ≤ C.d_pair i / 4 := by linarith [C.h100ε, (C.hd_bounds i).1]
      nlinarith [C.hm'Rpos]
    · intro b hb
      have hpotB_bound : potB C.G' (C.V' (C.σ i)) (S.D i) ≤
          ((C.V' (C.σ i)).card : ℝ) * Real.exp (0.04 * C.d_pair i * ((C.V' (C.σ i)).card : ℝ)) := by
        rw [C.hV'_card (C.σ i)]
        refine le_trans (hinv.hpotB i) ?_
        apply mul_le_mul_of_nonneg_left _ (le_of_lt C.hm'Rpos)
        apply Real.exp_le_exp.mpr
        have h1 : 8 * (S.c_exc_out i : ℝ) / C.α + 8 * (S.c_bal_out i : ℝ) ≤
            8 * (C.q_exc : ℝ) / C.α + 8 * (C.q_bal : ℝ) := by
          have hc1 : (S.c_exc_out i : ℝ) ≤ (C.q_exc : ℝ) := by exact_mod_cast hinv.h_exc_out_le i
          have hc2 : (S.c_bal_out i : ℝ) ≤ (C.q_bal : ℝ) := by exact_mod_cast hinv.h_bal_out_le i
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ 8)) (le_of_lt C.hα0)
          linarith
        nlinarith [le_trans h1 hexp_coeff, hp0]
      have hdel_lt : (pairArcCard C.G' (S.D i) {b} : ℝ) < C.d_pair i * (C.m' : ℝ) / 2 := by
        have := deg_lb_of_potB_bound C.G' (C.V' (C.σ i)) (S.D i) hp0
          (by rwa [C.hV'_card (C.σ i)]) hpotB_bound b (hB_sub i hb)
        rwa [C.hV'_card (C.σ i)] at this
      have hSR_b := (C.hSR i).2.2 b (hB_sub i hb)
      rw [C.hV'_card i, abs_le] at hSR_b
      have hsplit : pairArcCard C.G' (A i) {b} + pairArcCard C.G' (S.D i) {b} =
          pairArcCard C.G' (C.V' i) {b} :=
        pairArcCard_sdiff_left C.G' (C.V' i) (S.D i) b (hinv.hD_sub i)
      have hsplitR : (pairArcCard C.G' (A i) {b} : ℝ) + (pairArcCard C.G' (S.D i) {b} : ℝ) =
          (pairArcCard C.G' (C.V' i) {b} : ℝ) := by exact_mod_cast hsplit
      have hA_le : ((A i).card : ℝ) ≤ (C.m' : ℝ) := by
        rw [← C.hV'_card i]; exact_mod_cast Finset.card_le_card (hA_sub i)
      have h10ε : 10 * C.ε ≤ C.d_pair i / 4 := by linarith [C.h100ε, (C.hd_bounds i).1]
      nlinarith [C.hm'Rpos]
  -- Complementary degrees in F_path = S.F
  have hdOut_F : ∀ v : V, dOut S.F v = if (∃ i : Fin C.L, v ∈ A i) then 0 else 1 := fun v => by
    rcases C.mem_V0_or_V' v with hv0 | ⟨k, hvk⟩
    · have hnotA : ¬ ∃ i : Fin C.L, v ∈ A i := by
        rintro ⟨i, hi⟩
        exact Finset.disjoint_left.mp (C.hV0_disj i) hv0 (hA_sub i hi)
      rw [if_neg hnotA, (hinv.hdeg_V0 v hv0).1, habs, if_pos hv0]
    · by_cases hvD : v ∈ S.D k
      · have hnotA : ¬ ∃ i : Fin C.L, v ∈ A i := by
          rintro ⟨i, hi⟩
          have hki : k = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (C.hV'_disj hne) hvk (hA_sub i hi)
          subst hki
          exact (Finset.mem_sdiff.mp hi).2 hvD
        rw [if_neg hnotA, (hinv.hdeg_V' k v hvk).1, if_pos hvD]
      · have hmemA : ∃ i : Fin C.L, v ∈ A i := ⟨k, Finset.mem_sdiff.mpr ⟨hvk, hvD⟩⟩
        rw [if_pos hmemA, (hinv.hdeg_V' k v hvk).1, if_neg hvD]
  have hdIn_F : ∀ v : V, dIn S.F v = if (∃ i : Fin C.L, v ∈ B i) then 0 else 1 := fun v => by
    rcases C.mem_V0_or_V' v with hv0 | ⟨k, hvk⟩
    · have hnotB : ¬ ∃ i : Fin C.L, v ∈ B i := by
        rintro ⟨i, hi⟩
        exact Finset.disjoint_left.mp (C.hV0_disj (C.σ i)) hv0 (hB_sub i hi)
      rw [if_neg hnotB, (hinv.hdeg_V0 v hv0).2, habs, if_pos hv0]
    · by_cases hvD' : v ∈ S.D' (C.σ.symm k)
      · have hnotB : ¬ ∃ i : Fin C.L, v ∈ B i := by
          rintro ⟨i, hi⟩
          have hki : k = C.σ i := by
            by_contra hne
            exact Finset.disjoint_left.mp (C.hV'_disj hne) hvk (hB_sub i hi)
          have hi_eq : C.σ.symm k = i := by rw [hki, Equiv.symm_apply_apply]
          rw [hi_eq] at hvD'
          exact (Finset.mem_sdiff.mp hi).2 hvD'
        rw [if_neg hnotB, (hinv.hdeg_V' k v hvk).2, if_pos hvD']
      · have hmemB : ∃ i : Fin C.L, v ∈ B i :=
          ⟨C.σ.symm k, Finset.mem_sdiff.mpr ⟨by simpa using hvk, hvD'⟩⟩
        rw [if_pos hmemB, (hinv.hdeg_V' k v hvk).2, if_neg hvD']
  -- Connectivity proof
  have hconnect : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (∀ u v : V, (u, v) ∈ S.F → (u ∈ U ↔ v ∈ U)) →
      (∀ i : Fin C.L, (A i ∩ U).Nonempty → (A i \ U).Nonempty → False) →
      (∀ i : Fin C.L, ∀ a ∈ A i, ∀ b ∈ B i, a ∈ U ↔ b ∈ U) →
      False := by
    intro U hUne hUuniv hFinv hno_split hAB_iff
    have hA_ne : ∀ i : Fin C.L, (A i).Nonempty := fun i =>
      Finset.card_pos.mp (by have := hA_ge_m0 i; have := C.hm0; omega)
    have hA_mono : ∀ (i : Fin C.L) (a : V), a ∈ A i → (a ∈ U ↔ A i ⊆ U) := fun i a ha => by
      constructor
      · intro haU x hx
        by_contra hxU
        exact hno_split i ⟨a, Finset.mem_inter.mpr ⟨ha, haU⟩⟩ ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩⟩
      · intro hsub; exact hsub ha
    have hB_iff_A : ∀ (i : Fin C.L) (b : V), b ∈ B i → (b ∈ U ↔ A i ⊆ U) := fun i b hb => by
      obtain ⟨a, ha⟩ := hA_ne i
      exact (hAB_iff i a ha b hb).symm.trans (hA_mono i a ha)
    -- Step 1: A (σ⁻¹ k) ⊆ U ↔ A k ⊆ U via nonempty avail k = A k ∩ B (σ⁻¹ k)
    have hσ_shift : ∀ k : Fin C.L, A (C.σ.symm k) ⊆ U ↔ A k ⊆ U := fun k => by
      have hav_ne : (S.avail k).Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < ((S.avail k).card : ℝ) :=
          lt_of_lt_of_le (by have := C.hm'Rpos; positivity) (S.avail_card_ge hinv k)
        exact_mod_cast hpos)
      obtain ⟨z, hz⟩ := hav_ne
      have hzA : z ∈ A k :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
          fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)⟩
      have hzB : z ∈ B (C.σ.symm k) :=
        Finset.mem_sdiff.mpr ⟨by simpa using (Finset.mem_sdiff.mp hz).1,
          fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h)⟩
      exact (hB_iff_A (C.σ.symm k) z hzB).symm.trans (hA_mono k z hzA)
    -- Step 2: every cluster i has A i ⊆ U ↔ A z0 ⊆ U via the Step-1 chain witness
    let z0 : Fin C.L := ⟨0, C.hLpos⟩
    have hedge_iff : ∀ c k : Fin C.L,
        (∃ u ∈ S.D c, ∃ v ∈ S.D' k, (u, v) ∈ S.F) → (A c ⊆ U ↔ A k ⊆ U) := by
      rintro c k ⟨u, huD, v, hvD', huvF⟩
      have huB : u ∈ B (C.σ.symm c) :=
        Finset.mem_sdiff.mpr ⟨by simpa using hinv.hD_sub c huD,
          Finset.disjoint_left.mp (hinv.hDD'_disj c) huD⟩
      have hvA : v ∈ A (C.σ k) :=
        Finset.mem_sdiff.mpr ⟨hinv.hD'_sub k hvD',
          fun hvD => Finset.disjoint_left.mp (hinv.hDD'_disj (C.σ k)) hvD (by simpa using hvD')⟩
      have h1 : A c ⊆ U ↔ u ∈ U := (hσ_shift c).symm.trans (hB_iff_A (C.σ.symm c) u huB).symm
      have h2 : v ∈ U ↔ A k ⊆ U := (hA_mono (C.σ k) v hvA).trans (by
        have := hσ_shift (C.σ k); simpa [Equiv.symm_apply_apply] using this.symm)
      exact h1.trans ((hFinv u v huvF).trans h2)
    have hchain_iff : ∀ (w : List (Fin C.L)) (c k : Fin C.L),
        w.head? = some c → w.getLast? = some k →
        w.Chain' (fun x y => ∃ u ∈ S.D x, ∃ v ∈ S.D' y, (u, v) ∈ S.F) →
        (A c ⊆ U ↔ A k ⊆ U) := by
      intro w
      induction w with
      | nil => intro _ _ hh; simp at hh
      | cons x t ih =>
        intro c k hh hl hch
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl; exact Iff.rfl
        | cons y ts =>
          have hxy := hedge_iff x y (List.chain_cons.mp hch).1
          have htail := ih y k rfl (by simpa [List.getLast?_cons_cons] using hl) (List.Chain'.tail hch)
          exact hxy.trans htail
    have hall_A : ∀ i : Fin C.L, A i ⊆ U ↔ A z0 ⊆ U := fun i => by
      obtain ⟨w, wh, wl, wch⟩ := hconn i
      exact (hchain_iff w z0 i wh wl wch).symm
    -- Step 3: every vertex v ∈ V' k satisfies v ∈ U ↔ A z0 ⊆ U
    have hV'_iff : ∀ (k : Fin C.L) (v : V), v ∈ C.V' k → (v ∈ U ↔ A z0 ⊆ U) := fun k v hv => by
      by_cases hvD : v ∈ S.D k
      · have hvB : v ∈ B (C.σ.symm k) :=
          Finset.mem_sdiff.mpr ⟨by simpa using hv, Finset.disjoint_left.mp (hinv.hDD'_disj k) hvD⟩
        exact (hB_iff_A (C.σ.symm k) v hvB).trans ((hσ_shift k).trans (hall_A k))
      · have hvA : v ∈ A k := Finset.mem_sdiff.mpr ⟨hv, hvD⟩
        exact (hA_mono k v hvA).trans (hall_A k)
    -- Step 4: every vertex v : V satisfies v ∈ U ↔ A z0 ⊆ U
    have hall_V : ∀ v : V, v ∈ U ↔ A z0 ⊆ U := fun v => by
      rcases C.mem_V0_or_V' v with hv0 | ⟨k, hvk⟩
      · have hd1 : dOut S.F v = 1 := by
          rw [(hinv.hdeg_V0 v hv0).1, habs, if_pos hv0]
        have hpos : 0 < dOut S.F v := by omega
        obtain ⟨⟨v', w⟩, hvw⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter] at hvw
        have hveq : v' = v := hvw.2
        subst hveq
        have hw_not0 : w ∉ C.V0 := hinv.hF_no_V0_V0 v' w hvw.1 hv0
        rcases C.mem_V0_or_V' w with hw0 | ⟨k, hwk⟩
        · exact absurd hw0 hw_not0
        · exact (hFinv v' w hvw.1).trans (hV'_iff k w hwk)
      · exact hV'_iff k v hvk
    by_cases hzU : A z0 ⊆ U
    · apply hUuniv
      ext v
      exact ⟨fun _ => Finset.mem_univ v, fun _ => (hall_V v).mpr hzU⟩
    · obtain ⟨v, hvU⟩ := hUne
      exact hzU ((hall_V v).mp hvU)
  exact ⟨S.F, A, B, hinv.hF_sub, hinv.hF_loop, hA_sub, hB_sub,
    fun i => ⟨hA_ge_m0 i, hAB_eq i⟩, hSR_AB, hreg_AB, hmindeg_AB, hdOut_F, hdIn_F, hconnect⟩

end State

end ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PathAbsorb
