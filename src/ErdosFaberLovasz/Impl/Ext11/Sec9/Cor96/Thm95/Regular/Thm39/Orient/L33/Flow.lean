import Mathlib

/-!
# Bipartite degree-constrained subgraph existence (integral max-flow min-cut)

We prove a specialized form of the max-flow min-cut / Gale–Ore theorem:
given a finite bipartite edge set `E ⊆ X × Y`, target degrees `a : X → ℕ`,
`b : Y → ℕ` with `∑ a = ∑ b = R`, and the cut condition
`a(S) + b(T) ≤ R + e(S,T)` for all `S ⊆ X`, `T ⊆ Y`, there is a subgraph
`F ⊆ E` whose left degrees are exactly `a` and right degrees exactly `b`.

The proof is the Ford–Fulkerson augmenting path argument: if an admissible
subgraph `F` has `|F| < R`, then some unsaturated right vertex is reachable
from an unsaturated left vertex by an alternating residual walk; choosing a
shortest one gives a simple augmenting path whose toggle yields an admissible
`F'` with `|F'| = |F| + 1`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33

section Bipartite

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]

/-- Left degree of `x` in the bipartite edge set `F`. -/
def bdegL (F : Finset (X × Y)) (x : X) : ℕ := (F.filter (fun p => p.1 = x)).card

/-- Right degree of `y` in the bipartite edge set `F`. -/
def bdegR (F : Finset (X × Y)) (y : Y) : ℕ := (F.filter (fun p => p.2 = y)).card

/-- Number of edges of `E` from `S` to `T`. -/
def crossCount (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) : ℕ :=
  (E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card

/-- Admissible subgraph: contained in `E` with all degree bounds satisfied. -/
def BAdm (E : Finset (X × Y)) (a : X → ℕ) (b : Y → ℕ) (F : Finset (X × Y)) : Prop :=
  F ⊆ E ∧ (∀ x, bdegL F x ≤ a x) ∧ (∀ y, bdegR F y ≤ b y)

lemma card_eq_sum_bdegL (F : Finset (X × Y)) :
    F.card = ∑ x : X, bdegL F x := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (s := F)
    (fun p _ => Finset.mem_univ _)]
  rfl

lemma card_eq_sum_bdegR (F : Finset (X × Y)) :
    F.card = ∑ y : Y, bdegR F y := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (s := F)
    (fun p _ => Finset.mem_univ _)]
  rfl

lemma sum_bdegL_eq (F : Finset (X × Y)) (S : Finset X) :
    ∑ x ∈ S, bdegL F x = (F.filter (fun p => p.1 ∈ S)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (s := F.filter (fun p => p.1 ∈ S)) (fun p hp => (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hEq : (F.filter (fun p => p.1 = x)) =
      (F.filter (fun p => p.1 ∈ S)).filter (fun p => p.1 = x) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact ⟨⟨h.1, by rw [h.2]; exact hx⟩, h.2⟩
    · intro h; exact ⟨h.1.1, h.2⟩
  unfold bdegL
  rw [hEq]

lemma sum_bdegR_eq (F : Finset (X × Y)) (T : Finset Y) :
    ∑ y ∈ T, bdegR F y = (F.filter (fun p => p.2 ∈ T)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := T)
    (s := F.filter (fun p => p.2 ∈ T)) (fun p hp => (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hEq : (F.filter (fun p => p.2 = y)) =
      (F.filter (fun p => p.2 ∈ T)).filter (fun p => p.2 = y) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact ⟨⟨h.1, by rw [h.2]; exact hy⟩, h.2⟩
    · intro h; exact ⟨h.1.1, h.2⟩
  unfold bdegR
  rw [hEq]

/-- Residual step relation for the augmenting path argument. -/
def BStep (E F : Finset (X × Y)) : X ⊕ Y → X ⊕ Y → Prop
  | Sum.inl x, Sum.inr y => (x, y) ∈ E ∧ (x, y) ∉ F
  | Sum.inr y, Sum.inl x => (x, y) ∈ F
  | _, _ => False

/-- Residual walks of a given length from unsaturated left vertices. -/
inductive BWalk (E F : Finset (X × Y)) (a : X → ℕ) : ℕ → X ⊕ Y → Prop
  | source : ∀ x : X, bdegL F x < a x → BWalk E F a 0 (Sum.inl x)
  | step : ∀ (u v : X ⊕ Y) (n : ℕ),
      BWalk E F a n u → BStep E F u v → BWalk E F a (n + 1) v

/-- Residual reachability. -/
def BReach (E F : Finset (X × Y)) (a : X → ℕ) (v : X ⊕ Y) : Prop :=
  ∃ n : ℕ, BWalk E F a n v

lemma BWalk.zero_cases {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (h : BWalk E F a 0 v) : ∃ x : X, v = Sum.inl x ∧ bdegL F x < a x := by
  cases h with
  | source x hx => exact ⟨x, rfl, hx⟩

lemma BWalk.pos_cases {E F : Finset (X × Y)} {a : X → ℕ} {n : ℕ} {v : X ⊕ Y}
    (h : BWalk E F a n v) (hn : 0 < n) :
    ∃ u : X ⊕ Y, BWalk E F a (n - 1) u ∧ BStep E F u v := by
  cases h with
  | source x hx => omega
  | step u v' m hu hs => exact ⟨u, by simpa using hu, hs⟩

lemma BReach.step_closure {E F : Finset (X × Y)} {a : X → ℕ} {u v : X ⊕ Y}
    (hu : BReach E F a u) (hs : BStep E F u v) : BReach E F a v := by
  obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, BWalk.step u v n hn hs⟩

lemma BStep.side_cases {E F : Finset (X × Y)} {u v : X ⊕ Y} (h : BStep E F u v) :
    (∃ x y, u = Sum.inl x ∧ v = Sum.inr y) ∨ (∃ x y, u = Sum.inr y ∧ v = Sum.inl x) := by
  cases u with
  | inl x =>
      cases v with
      | inl y => simp [BStep] at h
      | inr y => exact Or.inl ⟨x, y, rfl, rfl⟩
  | inr y =>
      cases v with
      | inl x => exact Or.inr ⟨x, y, rfl, rfl⟩
      | inr y2 => simp [BStep] at h

lemma BWalk.side_parity {E F : Finset (X × Y)} {a : X → ℕ} {n : ℕ} {v : X ⊕ Y}
    (h : BWalk E F a n v) :
    (∃ y : Y, v = Sum.inr y) ↔ n % 2 = 1 := by
  induction h with
  | source x hx => simp
  | step u v n hu hs ih =>
      rcases BStep.side_cases hs with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
      · have hnot : ¬ (∃ y' : Y, (Sum.inl x : X ⊕ Y) = Sum.inr y') := by simp
        have hn : n % 2 ≠ 1 := by
          intro hc
          exact hnot (ih.mpr hc)
        have htrue : (∃ y' : Y, (Sum.inr y : X ⊕ Y) = Sum.inr y') := ⟨y, rfl⟩
        rw [iff_true_left htrue]
        omega
      · have htrue : (∃ y' : Y, (Sum.inr y : X ⊕ Y) = Sum.inr y') := ⟨y, rfl⟩
        have hn : n % 2 = 1 := ih.mp htrue
        have hnot : ¬ (∃ y' : Y, (Sum.inl x : X ⊕ Y) = Sum.inr y') := by simp
        rw [iff_false_left hnot]
        omega

/-- Minimal number of residual steps needed to reach `v` (0 if unreachable). -/
noncomputable def rdist (E F : Finset (X × Y)) (a : X → ℕ) (v : X ⊕ Y) : ℕ := by
  classical
  exact if h : BReach E F a v then Nat.find h else 0

lemma rdist_spec {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (h : BReach E F a v) : BWalk E F a (rdist E F a v) v := by
  classical
  unfold rdist
  rw [dif_pos h]
  exact Nat.find_spec h

lemma rdist_le {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y} {n : ℕ}
    (h : BWalk E F a n v) : rdist E F a v ≤ n := by
  classical
  have hv : BReach E F a v := ⟨n, h⟩
  unfold rdist
  rw [dif_pos hv]
  exact Nat.find_min' hv h

lemma rdist_source_zero {E F : Finset (X × Y)} {a : X → ℕ} {x : X}
    (hx : bdegL F x < a x) : rdist E F a (Sum.inl x) = 0 := by
  have h := BWalk.source (E := E) (F := F) (a := a) x hx
  exact Nat.le_zero.mp (rdist_le h)

/-- A reachable vertex at positive distance has a predecessor at distance one less. -/
lemma rdist_exists_pred {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) (hpos : 0 < rdist E F a v) :
    ∃ u : X ⊕ Y, BReach E F a u ∧ BStep E F u v ∧
      rdist E F a u + 1 = rdist E F a v := by
  have hw : BWalk E F a (rdist E F a v) v := rdist_spec hv
  obtain ⟨u, hu, hs⟩ := BWalk.pos_cases hw hpos
  have huR : BReach E F a u := ⟨_, hu⟩
  have hle1 : rdist E F a u ≤ rdist E F a v - 1 := rdist_le hu
  have hw2 : BWalk E F a (rdist E F a u + 1) v := by
    have hspec := rdist_spec huR
    exact BWalk.step u v (rdist E F a u) hspec hs
  have hle2 : rdist E F a v ≤ rdist E F a u + 1 := rdist_le hw2
  exact ⟨u, huR, hs, by omega⟩

/-- Chosen predecessor vertex. -/
noncomputable def predV (E F : Finset (X × Y)) (a : X → ℕ) (v : X ⊕ Y) : X ⊕ Y := by
  classical
  exact if h : ∃ u : X ⊕ Y, BReach E F a u ∧ BStep E F u v ∧
      rdist E F a u + 1 = rdist E F a v
    then Classical.choose h else v

lemma predV_spec {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (h : ∃ u : X ⊕ Y, BReach E F a u ∧ BStep E F u v ∧
      rdist E F a u + 1 = rdist E F a v) :
    BReach E F a (predV E F a v) ∧ BStep E F (predV E F a v) v ∧
      rdist E F a (predV E F a v) + 1 = rdist E F a v := by
  classical
  unfold predV
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- Vertices along the backward predecessor chain from `v`. -/
noncomputable def seqV (E F : Finset (X × Y)) (a : X → ℕ) (v : X ⊕ Y) : ℕ → X ⊕ Y
  | 0 => v
  | k + 1 => predV E F a (seqV E F a v k)

lemma seqV_zero (E F : Finset (X × Y)) (a : X → ℕ) (v : X ⊕ Y) :
    seqV E F a v 0 = v := rfl

lemma seqV_succ (E F : Finset (X × Y)) (a : X → ℕ) (v : X ⊕ Y) (k : ℕ) :
    seqV E F a v (k + 1) = predV E F a (seqV E F a v k) := rfl

/-- Properties of the predecessor chain up to the source. -/
lemma seqV_spec {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) :
    ∀ k ≤ rdist E F a v,
      BReach E F a (seqV E F a v k) ∧
      rdist E F a (seqV E F a v k) = rdist E F a v - k ∧
      (k < rdist E F a v → BStep E F (seqV E F a v (k + 1)) (seqV E F a v k)) := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨hv, by simp [seqV_zero], ?_⟩
      intro hpos
      have h := rdist_exists_pred hv hpos
      have hp := predV_spec h
      simpa [seqV_zero, seqV_succ] using hp.2.1
  | succ k ih =>
      intro hk
      have hk' : k ≤ rdist E F a v := by omega
      obtain ⟨hR, hd, _⟩ := ih hk'
      have hpos : 0 < rdist E F a (seqV E F a v k) := by omega
      have h := rdist_exists_pred hR hpos
      obtain ⟨hRp, hSp, hpEq⟩ := predV_spec h
      have hsucc : seqV E F a v (k + 1) = predV E F a (seqV E F a v k) := seqV_succ _ _ _ _ _
      have hRsucc : BReach E F a (seqV E F a v (k + 1)) := by rw [hsucc]; exact hRp
      refine ⟨hRsucc, ?_, ?_⟩
      · rw [hsucc]; omega
      · intro hk2
        have hpos2 : 0 < rdist E F a (seqV E F a v (k + 1)) := by
          rw [hsucc]; omega
        have h2 := rdist_exists_pred hRsucc hpos2
        obtain ⟨_, hSp2, _⟩ := predV_spec h2
        have hsucc2 : seqV E F a v (k + 1 + 1) = predV E F a (seqV E F a v (k + 1)) :=
          seqV_succ _ _ _ _ _
        rw [hsucc2]
        exact hSp2


lemma seqV_reach_rdist {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) {k : ℕ} (hk : k ≤ rdist E F a v) :
    BReach E F a (seqV E F a v k) ∧ rdist E F a (seqV E F a v k) = rdist E F a v - k := by
  have := seqV_spec hv k hk
  exact ⟨this.1, this.2.1⟩

lemma seqV_step {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) {k : ℕ} (hk : k < rdist E F a v) :
    BStep E F (seqV E F a v (k + 1)) (seqV E F a v k) :=
  (seqV_spec hv k (Nat.le_of_lt hk)).2.2 hk

lemma seqV_inj {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) {k l : ℕ}
    (hk : k ≤ rdist E F a v) (hl : l ≤ rdist E F a v)
    (heq : seqV E F a v k = seqV E F a v l) : k = l := by
  have hk' := (seqV_reach_rdist hv hk).2
  have hl' := (seqV_reach_rdist hv hl).2
  have hr : rdist E F a (seqV E F a v k) = rdist E F a (seqV E F a v l) := by rw [heq]
  omega

lemma seqV_side_right {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) {k : ℕ} (hk : k ≤ rdist E F a v)
    (hpar : (rdist E F a v - k) % 2 = 1) :
    ∃ y : Y, seqV E F a v k = Sum.inr y := by
  have hR := (seqV_reach_rdist hv hk).1
  have hd := (seqV_reach_rdist hv hk).2
  have hw := rdist_spec hR
  refine (BWalk.side_parity hw).mpr ?_
  rw [hd]; exact hpar

lemma seqV_side_left {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) {k : ℕ} (hk : k ≤ rdist E F a v)
    (hpar : (rdist E F a v - k) % 2 = 0) :
    ∃ x : X, seqV E F a v k = Sum.inl x := by
  have hR := (seqV_reach_rdist hv hk).1
  have hd := (seqV_reach_rdist hv hk).2
  have hw := rdist_spec hR
  have hnot : ¬ (∃ y : Y, seqV E F a v k = Sum.inr y) := by
    intro h
    have := (BWalk.side_parity hw).mp h
    rw [hd] at this
    omega
  cases h : seqV E F a v k with
  | inl x => exact ⟨x, rfl⟩
  | inr y => exact absurd ⟨y, h⟩ hnot

lemma seqV_source {E F : Finset (X × Y)} {a : X → ℕ} {v : X ⊕ Y}
    (hv : BReach E F a v) :
    ∃ x : X, seqV E F a v (rdist E F a v) = Sum.inl x ∧ bdegL F x < a x := by
  have hspec := seqV_reach_rdist hv (le_refl (rdist E F a v))
  have hR := hspec.1
  have hd0 : rdist E F a (seqV E F a v (rdist E F a v)) = 0 := by
    have := hspec.2; omega
  have hw := rdist_spec hR
  rw [hd0] at hw
  obtain ⟨x, hx, hlt⟩ := BWalk.zero_cases hw
  exact ⟨x, hx, hlt⟩

lemma sum_univ_split {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    (∑ x : α, f x) = (∑ x ∈ S, f x) + (∑ x ∈ Finset.univ \ S, f x) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]

/-- If `F` is admissible and `|F| < R`, some reachable right vertex is unsaturated. -/
lemma exists_unsaturated_right
    {E : Finset (X × Y)} {a : X → ℕ} {b : Y → ℕ} {R : ℕ}
    (hR : R = ∑ x : X, a x) (hR' : R = ∑ y : Y, b y)
    (hcut : ∀ S : Finset X, ∀ T : Finset Y,
      (∑ x ∈ S, a x) + (∑ y ∈ T, b y) ≤ R + crossCount E S T)
    {F : Finset (X × Y)} (hF : BAdm E a b F) (hlt : F.card < R) :
    ∃ y : Y, BReach E F a (Sum.inr y) ∧ bdegR F y < b y := by
  classical
  by_contra hcon
  push_neg at hcon
  set A : Finset X := Finset.univ.filter (fun x => BReach E F a (Sum.inl x)) with hA
  set B : Finset Y := Finset.univ.filter (fun y => BReach E F a (Sum.inr y)) with hB
  set Ac : Finset X := Finset.univ \ A with hAc
  set Bc : Finset Y := Finset.univ \ B with hBc
  have memA : ∀ x : X, x ∈ A ↔ BReach E F a (Sum.inl x) := by
    intro x; rw [hA]; simp
  have memB : ∀ y : Y, y ∈ B ↔ BReach E F a (Sum.inr y) := by
    intro y; rw [hB]; simp
  have memAc : ∀ x : X, x ∈ Ac ↔ x ∉ A := by
    intro x; rw [hAc]; simp
  have memBc : ∀ y : Y, y ∈ Bc ↔ y ∉ B := by
    intro y; rw [hBc]; simp
  have hAcdeg : ∀ x ∈ Ac, bdegL F x = a x := by
    intro x hx
    have hxA : x ∉ A := (memAc x).mp hx
    have hle := hF.2.1 x
    have hnotlt : ¬ bdegL F x < a x := by
      intro hlt'
      exact hxA ((memA x).mpr ⟨0, BWalk.source x hlt'⟩)
    omega
  have hBdeg : ∀ y ∈ B, bdegR F y = b y := by
    intro y hy
    have hle := hF.2.2 y
    have hge : b y ≤ bdegR F y := hcon y ((memB y).mp hy)
    omega
  have hnoAcB : ∀ p ∈ F, p.1 ∉ A → p.2 ∈ B → False := by
    intro p hpF hpA hpB
    obtain ⟨x, y⟩ := p
    have hB' : BReach E F a (Sum.inr y) := (memB y).mp hpB
    have hstep : BStep E F (Sum.inr y) (Sum.inl x) := by
      simpa [BStep] using hpF
    have hx : BReach E F a (Sum.inl x) := BReach.step_closure hB' hstep
    exact hpA ((memA x).mpr hx)
  have hEABc : ∀ p ∈ E, p.1 ∈ A → p.2 ∈ Bc → p ∈ F := by
    intro p hpE hpA hpBc
    obtain ⟨x, y⟩ := p
    by_contra hpF
    have hx : BReach E F a (Sum.inl x) := (memA x).mp hpA
    have hy_not : y ∉ B := (memBc y).mp hpBc
    have hstep : BStep E F (Sum.inl x) (Sum.inr y) := by
      simp [BStep, hpE, hpF]
    have hy : BReach E F a (Sum.inr y) := BReach.step_closure hx hstep
    exact hy_not ((memB y).mpr hy)
  -- first filter identity: F(A,B) = F(*,B)
  have hF1 : (F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)).card = ∑ y ∈ B, bdegR F y := by
    have heq : F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) = F.filter (fun p => p.2 ∈ B) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1, h.2.2⟩
      · intro h
        exact ⟨h.1, by by_contra hpA; exact hnoAcB p h.1 hpA h.2, h.2⟩
    rw [heq, ← sum_bdegR_eq]
  -- second filter identity: F(A,Bc) = E(A,Bc)
  have hF2 : (F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Bc)).card = crossCount E A Bc := by
    have heq : F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Bc) =
        E.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Bc) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨hF.1 h.1, h.2⟩
      · intro h; exact ⟨hEABc p h.1 h.2.1 h.2.2, h.2⟩
    rw [heq]; rfl
  -- splitting F(A,*)
  have hsplitF : (F.filter (fun p => p.1 ∈ A)).card =
      (F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)).card +
      (F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Bc)).card := by
    have heq : F.filter (fun p => p.1 ∈ A) =
        (F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)) ∪
        (F.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Bc)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      rw [memBc]
      tauto
    rw [heq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact ((memBc p.2).mp hp2.2.2) hp1.2.2
  have hAdeg : (∑ x ∈ A, bdegL F x) = (∑ y ∈ B, b y) + crossCount E A Bc := by
    rw [sum_bdegL_eq, hsplitF, hF1, hF2]
    congr 1
    exact Finset.sum_congr rfl fun y hy => hBdeg y hy
  have hcard : F.card = (∑ x ∈ Ac, a x) + (∑ y ∈ B, b y) + crossCount E A Bc := by
    rw [card_eq_sum_bdegL, sum_univ_split A (fun x => bdegL F x), hAdeg]
    have hAc2 : ∑ x ∈ Ac, bdegL F x = ∑ x ∈ Ac, a x :=
      Finset.sum_congr rfl fun x hx => hAcdeg x hx
    rw [hAc2]
    ring
  have hsumA : (∑ x ∈ A, a x) + (∑ x ∈ Ac, a x) = R := by
    rw [hR, sum_univ_split A a]
  have hsumB : (∑ y ∈ B, b y) + (∑ y ∈ Bc, b y) = R := by
    rw [hR', sum_univ_split B b]
  have hcutA := hcut A Bc
  omega


noncomputable def mkPair (u v : X ⊕ Y) : X × Y :=
  match u, v with
  | Sum.inl x, Sum.inr y => (x, y)
  | _, _ => (Classical.arbitrary X, Classical.arbitrary Y)

lemma mkPair_inl_inr (x : X) (y : Y) : mkPair (Sum.inl x) (Sum.inr y) = (x, y) := rfl

lemma bdegL_image_mkPair {ι : Type} [DecidableEq ι] {s : Finset ι} {f g : ι → X ⊕ Y}
    (hL : ∀ i ∈ s, ∃ x : X, f i = Sum.inl x)
    (hR : ∀ i ∈ s, ∃ y : Y, g i = Sum.inr y)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (x : X) :
    bdegL (s.image (fun i => mkPair (f i) (g i))) x =
      (s.filter (fun i => f i = Sum.inl x)).card := by
  classical
  unfold bdegL
  have h1 : (s.image (fun i => mkPair (f i) (g i))).filter (fun p => p.1 = x) =
      (s.filter (fun i => (mkPair (f i) (g i)).1 = x)).image
        (fun i => mkPair (f i) (g i)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hp⟩; exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hp⟩
  have h2 : s.filter (fun i => (mkPair (f i) (g i)).1 = x) =
      s.filter (fun i => f i = Sum.inl x) := by
    refine Finset.filter_congr fun i hi => ?_
    obtain ⟨a, ha⟩ := hL i hi
    obtain ⟨b, hb⟩ := hR i hi
    rw [ha, hb]
    simp [mkPair]
  have hinj' : Set.InjOn (fun i => mkPair (f i) (g i))
      ↑(s.filter (fun i => f i = Sum.inl x)) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
    obtain ⟨a, ha⟩ := hL i hi.1
    obtain ⟨b, hb⟩ := hR i hi.1
    obtain ⟨a', ha'⟩ := hL j hj.1
    obtain ⟨b', hb'⟩ := hR j hj.1
    dsimp only at heq
    rw [ha, hb] at heq
    rw [ha', hb'] at heq
    simp only [mkPair, Prod.mk.injEq] at heq
    exact hinj i hi.1 j hj.1 (by rw [ha, ha', heq.1])
  rw [h1, h2, Finset.card_image_of_injOn hinj']

lemma bdegR_image_mkPair {ι : Type} [DecidableEq ι] {s : Finset ι} {f g : ι → X ⊕ Y}
    (hL : ∀ i ∈ s, ∃ x : X, f i = Sum.inl x)
    (hR : ∀ i ∈ s, ∃ y : Y, g i = Sum.inr y)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) (y : Y) :
    bdegR (s.image (fun i => mkPair (f i) (g i))) y =
      (s.filter (fun i => g i = Sum.inr y)).card := by
  classical
  unfold bdegR
  have h1 : (s.image (fun i => mkPair (f i) (g i))).filter (fun p => p.2 = y) =
      (s.filter (fun i => (mkPair (f i) (g i)).2 = y)).image
        (fun i => mkPair (f i) (g i)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hp⟩; exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hp⟩
  have h2 : s.filter (fun i => (mkPair (f i) (g i)).2 = y) =
      s.filter (fun i => g i = Sum.inr y) := by
    refine Finset.filter_congr fun i hi => ?_
    obtain ⟨a, ha⟩ := hL i hi
    obtain ⟨b, hb⟩ := hR i hi
    rw [ha, hb]
    simp [mkPair]
  have hinj' : Set.InjOn (fun i => mkPair (f i) (g i))
      ↑(s.filter (fun i => g i = Sum.inr y)) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
    obtain ⟨a, ha⟩ := hL i hi.1
    obtain ⟨b, hb⟩ := hR i hi.1
    obtain ⟨a', ha'⟩ := hL j hj.1
    obtain ⟨b', hb'⟩ := hR j hj.1
    dsimp only at heq
    rw [ha, hb] at heq
    rw [ha', hb'] at heq
    simp only [mkPair, Prod.mk.injEq] at heq
    exact hinj i hi.1 j hj.1 (by rw [hb, hb', heq.2])
  rw [h1, h2, Finset.card_image_of_injOn hinj']

lemma card_prefix_filter_le_indicator {α : Type} [DecidableEq α] (m : ℕ) (g : ℕ → α) (a : α)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, g i = g j → i = j) :
    ((Finset.range (m + 1)).filter (fun i => g i = a)).card ≤
      ((Finset.range m).filter (fun i => g i = a)).card +
        (if g m = a then 1 else 0) := by
  classical
  set SA := (Finset.range (m + 1)).filter (fun i => g i = a) with hSA
  set SR := (Finset.range m).filter (fun i => g i = a) with hSR
  have memSA : ∀ i, i ∈ SA ↔ i < m + 1 ∧ g i = a := by
    intro i; rw [hSA]; simp
  have memSR : ∀ i, i ∈ SR ↔ i < m ∧ g i = a := by
    intro i; rw [hSR]; simp
  have hSAle1 : SA.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [memSA] at hi hj
    exact hinj i (by omega) j (by omega) (by rw [hi.2, hj.2])
  have hSRsub : SR ⊆ SA := by
    intro i hi
    rw [memSR] at hi
    rw [memSA]
    exact ⟨by omega, hi.2⟩
  by_cases hm : g m = a
  · rw [if_pos hm]
    have hmSA : m ∈ SA := (memSA m).mpr ⟨by omega, hm⟩
    have hSAeq : SA = {m} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hmSA, ?_⟩
      intro x hx
      rw [memSA] at hx
      exact hinj x (by omega) m (by omega) (by rw [hx.2, hm])
    have hSRempty : SR = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro x hx
      rw [memSR] at hx
      have hxSA : x ∈ SA := hSRsub ((memSR x).mpr hx)
      rw [hSAeq] at hxSA
      simp at hxSA
      omega
    rw [hSAeq, hSRempty]
    simp
  · rw [if_neg hm]
    have hSASR : SA ⊆ SR := by
      intro i hi
      rw [memSA] at hi
      rw [memSR]
      have hne : i ≠ m := by
        intro he; subst he; exact hm hi.2
      exact ⟨by omega, hi.2⟩
    have := Finset.card_le_card hSASR
    omega

lemma card_succ_filter_le_indicator {α : Type} [DecidableEq α] (m : ℕ) (g : ℕ → α) (a : α)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, g i = g j → i = j) :
    ((Finset.range (m + 1)).filter (fun i => g i = a)).card ≤
      ((Finset.range m).filter (fun i => g (i + 1) = a)).card +
        (if g 0 = a then 1 else 0) := by
  classical
  set SA := (Finset.range (m + 1)).filter (fun i => g i = a) with hSA
  set SR := (Finset.range m).filter (fun i => g (i + 1) = a) with hSR
  have memSA : ∀ i, i ∈ SA ↔ i < m + 1 ∧ g i = a := by
    intro i; rw [hSA]; simp
  have memSR : ∀ i, i ∈ SR ↔ i < m ∧ g (i + 1) = a := by
    intro i; rw [hSR]; simp
  by_cases h0 : g 0 = a
  · rw [if_pos h0]
    have hSAeq : SA = {0} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨(memSA 0).mpr ⟨by omega, h0⟩, ?_⟩
      intro x hx
      rw [memSA] at hx
      exact hinj x (by omega) 0 (by omega) (by rw [hx.2, h0])
    have hSRempty : SR = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro i hi
      rw [memSR] at hi
      have := hinj (i + 1) (by omega) 0 (by omega) (by rw [hi.2, h0])
      omega
    rw [hSAeq, hSRempty]
    simp
  · rw [if_neg h0]
    have hmap : ∀ i ∈ SA, i - 1 ∈ SR := by
      intro i hi
      rw [memSA] at hi
      rw [memSR]
      have hi0 : i ≠ 0 := by
        intro he; subst he; exact h0 hi.2
      refine ⟨by omega, ?_⟩
      have : i - 1 + 1 = i := by omega
      rw [this]; exact hi.2
    have hinjmap : Set.InjOn (fun i => i - 1) ↑SA := by
      intro i hi j hj heq
      dsimp only at heq
      rw [Finset.mem_coe, memSA] at hi hj
      have hi1 : 1 ≤ i := by
        have : i ≠ 0 := by intro he; subst he; exact h0 hi.2
        omega
      have hj1 : 1 ≤ j := by
        have : j ≠ 0 := by intro he; subst he; exact h0 hj.2
        omega
      omega
    have hcardimg : (SA.image (fun i => i - 1)).card = SA.card :=
      Finset.card_image_of_injOn hinjmap
    have hsub : SA.image (fun i => i - 1) ⊆ SR := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact hmap i hi
    have := Finset.card_le_card hsub
    omega


/-- One augmenting step: if `|F| < R`, some admissible `F'` has `|F'| = |F| + 1`. -/
lemma exists_augment
    {E : Finset (X × Y)} {a : X → ℕ} {b : Y → ℕ} {R : ℕ}
    (hR : R = ∑ x : X, a x) (hR' : R = ∑ y : Y, b y)
    (hcut : ∀ S : Finset X, ∀ T : Finset Y,
      (∑ x ∈ S, a x) + (∑ y ∈ T, b y) ≤ R + crossCount E S T)
    {F : Finset (X × Y)} (hF : BAdm E a b F) (hlt : F.card < R) :
    ∃ F' : Finset (X × Y), BAdm E a b F' ∧ F'.card = F.card + 1 := by
  classical
  obtain ⟨y0, hy0reach, hy0lt⟩ := exists_unsaturated_right hR hR' hcut hF hlt
  set v : X ⊕ Y := Sum.inr y0 with hv
  have hreach : BReach E F a v := by rw [hv]; exact hy0reach
  set d : ℕ := rdist E F a v with hd
  have hdodd : d % 2 = 1 := by
    rw [hd]
    have hw := rdist_spec hreach
    exact (BWalk.side_parity hw).mp ⟨y0, by rw [hv]⟩
  set m : ℕ := d / 2 with hm
  have hdm : d = 2 * m + 1 := by
    have h := Nat.div_add_mod d 2
    rw [← hm] at h
    rw [hdodd] at h
    omega
  set sq : ℕ → X ⊕ Y := seqV E F a v with hsq
  have hsq_step : ∀ k < d, BStep E F (sq (k + 1)) (sq k) := by
    intro k hk
    have h := seqV_step hreach (k := k) (by rw [← hd]; exact hk)
    rwa [hsq]
  have hsq_inj : ∀ k ≤ d, ∀ l ≤ d, sq k = sq l → k = l := by
    intro k hk l hl heq
    rw [hsq] at heq
    exact seqV_inj hreach (by rw [← hd]; exact hk) (by rw [← hd]; exact hl) heq
  have hright_even : ∀ i ≤ m, ∃ y : Y, sq (2 * i) = Sum.inr y := by
    intro i hi
    have hpar : (rdist E F a v - 2 * i) % 2 = 1 := by
      rw [← hd]; omega
    have h := seqV_side_right hreach (k := 2 * i) (by rw [← hd]; omega) hpar
    rwa [hsq]
  have hleft_odd : ∀ i ≤ m, ∃ x : X, sq (2 * i + 1) = Sum.inl x := by
    intro i hi
    have hpar : (rdist E F a v - (2 * i + 1)) % 2 = 0 := by
      rw [← hd]; omega
    have h := seqV_side_left hreach (k := 2 * i + 1) (by rw [← hd]; omega) hpar
    rwa [hsq]
  obtain ⟨x0, hx0seq, hx0lt⟩ := seqV_source (E := E) (F := F) (a := a) hreach
  have hx0 : sq (2 * m + 1) = Sum.inl x0 := by
    rw [hsq]
    have hdm' : 2 * m + 1 = rdist E F a v := by rw [← hd]; omega
    rw [hdm']
    exact hx0seq
  have hsq0 : sq 0 = Sum.inr y0 := by
    rw [hsq, seqV_zero]
  set Eadd : Finset (X × Y) :=
    (Finset.range (m + 1)).image (fun i => mkPair (sq (2 * i + 1)) (sq (2 * i))) with hEadd
  set Erem : Finset (X × Y) :=
    (Finset.range m).image (fun i => mkPair (sq (2 * i + 1)) (sq (2 * i + 2))) with hErem
  have hEadd_sub : Eadd ⊆ E := by
    intro p hp
    rw [hEadd] at hp
    simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨y, hy⟩ := hright_even i (by omega)
    obtain ⟨x, hx⟩ := hleft_odd i (by omega)
    have hstep := hsq_step (2 * i) (by omega)
    rw [hx, hy] at hstep
    rw [hx, hy]
    exact hstep.1
  have hEadd_notF : ∀ p ∈ Eadd, p ∉ F := by
    intro p hp hpF
    rw [hEadd] at hp
    simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨y, hy⟩ := hright_even i (by omega)
    obtain ⟨x, hx⟩ := hleft_odd i (by omega)
    have hstep := hsq_step (2 * i) (by omega)
    rw [hx, hy] at hstep
    rw [hx, hy] at hpF
    exact hstep.2 hpF
  have hErem_sub : Erem ⊆ F := by
    intro p hp
    rw [hErem] at hp
    simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨y, hy⟩ := hright_even (i + 1) (by omega)
    have hy' : sq (2 * i + 2) = Sum.inr y := by
      have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
      rwa [h2] at hy
    obtain ⟨x, hx⟩ := hleft_odd i (by omega)
    have hstep := hsq_step (2 * i + 1) (by omega)
    rw [hx, hy'] at hstep
    rw [hx, hy']
    exact hstep
  have hEadd_card : Eadd.card = m + 1 := by
    rw [hEadd]
    have hinj : Set.InjOn (fun i => mkPair (sq (2 * i + 1)) (sq (2 * i)))
        ↑(Finset.range (m + 1)) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      obtain ⟨y1, hy1⟩ := hright_even i (by omega)
      obtain ⟨x1, hx1⟩ := hleft_odd i (by omega)
      obtain ⟨y2, hy2⟩ := hright_even j (by omega)
      obtain ⟨x2, hx2⟩ := hleft_odd j (by omega)
      dsimp only at hij
      rw [hx1, hy1] at hij
      rw [hx2, hy2] at hij
      simp only [mkPair, Prod.mk.injEq] at hij
      have h1 : sq (2 * i + 1) = sq (2 * j + 1) := by rw [hx1, hx2, hij.1]
      have := hsq_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) h1
      omega
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hErem_card : Erem.card = m := by
    rw [hErem]
    have hinj : Set.InjOn (fun i => mkPair (sq (2 * i + 1)) (sq (2 * i + 2)))
        ↑(Finset.range m) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      obtain ⟨y1, hy1⟩ := hright_even (i + 1) (by omega)
      have hy1' : sq (2 * i + 2) = Sum.inr y1 := by
        have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
        rwa [h2] at hy1
      obtain ⟨x1, hx1⟩ := hleft_odd i (by omega)
      obtain ⟨y2, hy2⟩ := hright_even (j + 1) (by omega)
      have hy2' : sq (2 * j + 2) = Sum.inr y2 := by
        have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
        rwa [h2] at hy2
      obtain ⟨x2, hx2⟩ := hleft_odd j (by omega)
      dsimp only at hij
      rw [hx1, hy1'] at hij
      rw [hx2, hy2'] at hij
      simp only [mkPair, Prod.mk.injEq] at hij
      have h1 : sq (2 * i + 1) = sq (2 * j + 1) := by rw [hx1, hx2, hij.1]
      have := hsq_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) h1
      omega
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hEadd_left : ∀ x : X, bdegL Eadd x =
      ((Finset.range (m + 1)).filter (fun i => sq (2 * i + 1) = Sum.inl x)).card := by
    intro x
    rw [hEadd]
    refine bdegL_image_mkPair (s := Finset.range (m + 1))
      (f := fun i => sq (2 * i + 1)) (g := fun i => sq (2 * i)) ?_ ?_ ?_ x
    · intro i hi; rw [Finset.mem_range] at hi; exact hleft_odd i (by omega)
    · intro i hi; rw [Finset.mem_range] at hi; exact hright_even i (by omega)
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      have := hsq_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) hij
      omega
  have hErem_left : ∀ x : X, bdegL Erem x =
      ((Finset.range m).filter (fun i => sq (2 * i + 1) = Sum.inl x)).card := by
    intro x
    rw [hErem]
    refine bdegL_image_mkPair (s := Finset.range m)
      (f := fun i => sq (2 * i + 1)) (g := fun i => sq (2 * i + 2)) ?_ ?_ ?_ x
    · intro i hi; rw [Finset.mem_range] at hi; exact hleft_odd i (by omega)
    · intro i hi; rw [Finset.mem_range] at hi
      obtain ⟨y, hy⟩ := hright_even (i + 1) (by omega)
      have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
      exact ⟨y, by rwa [h2] at hy⟩
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      have := hsq_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) hij
      omega
  have hEadd_right : ∀ y : Y, bdegR Eadd y =
      ((Finset.range (m + 1)).filter (fun i => sq (2 * i) = Sum.inr y)).card := by
    intro y
    rw [hEadd]
    refine bdegR_image_mkPair (s := Finset.range (m + 1))
      (f := fun i => sq (2 * i + 1)) (g := fun i => sq (2 * i)) ?_ ?_ ?_ y
    · intro i hi; rw [Finset.mem_range] at hi; exact hleft_odd i (by omega)
    · intro i hi; rw [Finset.mem_range] at hi; exact hright_even i (by omega)
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      have := hsq_inj (2 * i) (by omega) (2 * j) (by omega) hij
      omega
  have hErem_right : ∀ y : Y, bdegR Erem y =
      ((Finset.range m).filter (fun i => sq (2 * i + 2) = Sum.inr y)).card := by
    intro y
    rw [hErem]
    refine bdegR_image_mkPair (s := Finset.range m)
      (f := fun i => sq (2 * i + 1)) (g := fun i => sq (2 * i + 2)) ?_ ?_ ?_ y
    · intro i hi; rw [Finset.mem_range] at hi; exact hleft_odd i (by omega)
    · intro i hi; rw [Finset.mem_range] at hi
      obtain ⟨yy, hyy⟩ := hright_even (i + 1) (by omega)
      have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
      exact ⟨yy, by rwa [h2] at hyy⟩
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      dsimp only at hij
      have h2i : 2 * i + 2 = 2 * (i + 1) := by ring
      have h2j : 2 * j + 2 = 2 * (j + 1) := by ring
      rw [h2i, h2j] at hij
      have := hsq_inj (2 * (i + 1)) (by omega) (2 * (j + 1)) (by omega) hij
      omega
  have hleft_le : ∀ x : X, bdegL Eadd x ≤ bdegL Erem x + (if x = x0 then 1 else 0) := by
    intro x
    rw [hEadd_left x, hErem_left x]
    have hinj : ∀ i ≤ m, ∀ j ≤ m, (fun i => sq (2 * i + 1)) i = (fun i => sq (2 * i + 1)) j → i = j := by
      intro i hi j hj hij
      dsimp only at hij
      have := hsq_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) hij
      omega
    have h := card_prefix_filter_le_indicator m (fun i => sq (2 * i + 1)) (Sum.inl x) hinj
    have hind : (if (fun i => sq (2 * i + 1)) m = Sum.inl x then (1 : ℕ) else 0) =
        (if x = x0 then 1 else 0) := by
      dsimp only
      rw [show 2 * m + 1 = 2 * m + 1 from rfl, hx0]
      by_cases hxx : x = x0
      · subst hxx; simp
      · have hne : x0 ≠ x := Ne.symm hxx
        simp [hxx, hne]
    simpa [hind] using h
  have hright_le : ∀ y : Y, bdegR Eadd y ≤ bdegR Erem y + (if y = y0 then 1 else 0) := by
    intro y
    rw [hEadd_right y, hErem_right y]
    have hinj : ∀ i ≤ m, ∀ j ≤ m, (fun i => sq (2 * i)) i = (fun i => sq (2 * i)) j → i = j := by
      intro i hi j hj hij
      dsimp only at hij
      have := hsq_inj (2 * i) (by omega) (2 * j) (by omega) hij
      omega
    have h := card_succ_filter_le_indicator m (fun i => sq (2 * i)) (Sum.inr y) hinj
    have hconv : (Finset.range m).filter (fun i => (fun i => sq (2 * i)) (i + 1) = Sum.inr y) =
        (Finset.range m).filter (fun i => sq (2 * i + 2) = Sum.inr y) := by
      refine Finset.filter_congr fun i _ => ?_
      dsimp only
      have h2 : 2 * (i + 1) = 2 * i + 2 := by ring
      rw [h2]
    rw [hconv] at h
    have hind : (if sq 0 = Sum.inr y then (1 : ℕ) else 0) =
        (if y = y0 then 1 else 0) := by
      rw [hsq0]
      by_cases hyy : y = y0
      · subst hyy; simp
      · have hne : y0 ≠ y := Ne.symm hyy
        simp [hyy, hne]
    simpa [hind] using h
  set F' : Finset (X × Y) := (F \ Erem) ∪ Eadd with hF'
  have hdisj1 : Disjoint (F \ Erem) Eadd := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hEadd_notF p hp2 (Finset.mem_sdiff.mp hp1).1
  have hLsplit : ∀ x : X, bdegL F' x = bdegL (F \ Erem) x + bdegL Eadd x := by
    intro x
    unfold bdegL
    rw [hF', Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1)]
  have hLsdiff : ∀ x : X, bdegL (F \ Erem) x = bdegL F x - bdegL Erem x := by
    intro x
    unfold bdegL
    have hsub : Erem.filter (fun p => p.1 = x) ⊆ F.filter (fun p => p.1 = x) :=
      Finset.filter_subset_filter (fun p => p.1 = x) hErem_sub
    have heq : (F \ Erem).filter (fun p => p.1 = x) =
        (F.filter (fun p => p.1 = x)) \ (Erem.filter (fun p => p.1 = x)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff hsub]
  have hRsplit : ∀ y : Y, bdegR F' y = bdegR (F \ Erem) y + bdegR Eadd y := by
    intro y
    unfold bdegR
    rw [hF', Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1)]
  have hRsdiff : ∀ y : Y, bdegR (F \ Erem) y = bdegR F y - bdegR Erem y := by
    intro y
    unfold bdegR
    have hsub : Erem.filter (fun p => p.2 = y) ⊆ F.filter (fun p => p.2 = y) :=
      Finset.filter_subset_filter (fun p => p.2 = y) hErem_sub
    have heq : (F \ Erem).filter (fun p => p.2 = y) =
        (F.filter (fun p => p.2 = y)) \ (Erem.filter (fun p => p.2 = y)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff hsub]
  have hLbound : ∀ x : X, bdegL F' x ≤ bdegL F x + (if x = x0 then 1 else 0) := by
    intro x
    rw [hLsplit x, hLsdiff x]
    have hle := hleft_le x
    have hle' : bdegL Erem x ≤ bdegL F x := by
      unfold bdegL
      exact Finset.card_le_card (Finset.filter_subset_filter (fun p => p.1 = x) hErem_sub)
    omega
  have hRbound : ∀ y : Y, bdegR F' y ≤ bdegR F y + (if y = y0 then 1 else 0) := by
    intro y
    rw [hRsplit y, hRsdiff y]
    have hle := hright_le y
    have hle' : bdegR Erem y ≤ bdegR F y := by
      unfold bdegR
      exact Finset.card_le_card (Finset.filter_subset_filter (fun p => p.2 = y) hErem_sub)
    omega
  have hF'_sub : F' ⊆ E := by
    intro p hp
    rw [hF'] at hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hF.1 (Finset.mem_sdiff.mp h).1
    · exact hEadd_sub h
  have hF'_card : F'.card = F.card + 1 := by
    rw [hF', Finset.card_union_of_disjoint hdisj1]
    have hsd : (F \ Erem).card = F.card - m := by
      rw [Finset.card_sdiff hErem_sub, hErem_card]
    have hmle : m ≤ F.card := by
      have := Finset.card_le_card hErem_sub
      omega
    rw [hsd, hEadd_card]
    omega
  refine ⟨F', ⟨hF'_sub, ?_, ?_⟩, hF'_card⟩
  · intro x
    have hb := hLbound x
    have hle := hF.2.1 x
    by_cases hx : x = x0
    · rw [hx] at hb hle ⊢
      rw [if_pos rfl] at hb
      omega
    · rw [if_neg hx] at hb
      omega
  · intro y
    have hb := hRbound y
    have hle := hF.2.2 y
    by_cases hy : y = y0
    · rw [hy] at hb hle ⊢
      rw [if_pos rfl] at hb
      omega
    · rw [if_neg hy] at hb
      omega


/-- **Bipartite degree-constrained subgraph theorem**: if the cut condition
holds, there is a subgraph `F ⊆ E` with the prescribed left and right degrees. -/
theorem exists_bipartite_degree_subgraph
    (E : Finset (X × Y)) (a : X → ℕ) (b : Y → ℕ)
    (hsum : ∑ x : X, a x = ∑ y : Y, b y)
    (hcut : ∀ S : Finset X, ∀ T : Finset Y,
      (∑ x ∈ S, a x) + (∑ y ∈ T, b y) ≤ (∑ x : X, a x) + crossCount E S T) :
    ∃ F : Finset (X × Y), F ⊆ E ∧
      (∀ x, bdegL F x = a x) ∧ (∀ y, bdegR F y = b y) := by
  classical
  set R : ℕ := ∑ x : X, a x with hR
  have hR' : R = ∑ y : Y, b y := by rw [hR]; exact hsum
  have hcutR : ∀ S : Finset X, ∀ T : Finset Y,
      (∑ x ∈ S, a x) + (∑ y ∈ T, b y) ≤ R + crossCount E S T := by
    intro S T; rw [hR]; exact hcut S T
  have hexists : ∀ k ≤ R, ∃ F : Finset (X × Y), BAdm E a b F ∧ F.card = k := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨∅, ⟨Finset.empty_subset E, ?_, ?_⟩, rfl⟩
        · intro x; simp [bdegL]
        · intro y; simp [bdegR]
    | succ k ih =>
        intro hk
        obtain ⟨F, hF, hFcard⟩ := ih (by omega)
        have hlt : F.card < R := by omega
        obtain ⟨F', hF', hF'card⟩ := exists_augment hR hR' hcutR hF hlt
        exact ⟨F', hF', by omega⟩
  obtain ⟨F, hF, hFcard⟩ := hexists R le_rfl
  have hLdeg : ∀ x : X, bdegL F x = a x := by
    have heqsum : ∑ x : X, bdegL F x = ∑ x : X, a x := by
      rw [← card_eq_sum_bdegL, hFcard]
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun x => bdegL F x) (g := a) (fun x _ => hF.2.1 x)).mp (by simpa using heqsum)
    intro x
    exact hall x (Finset.mem_univ x)
  have hRdeg : ∀ y : Y, bdegR F y = b y := by
    have heqsum : ∑ y : Y, bdegR F y = ∑ y : Y, b y := by
      rw [← card_eq_sum_bdegR, hFcard]
      exact hR'
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun y => bdegR F y) (g := b) (fun y _ => hF.2.2 y)).mp (by simpa using heqsum)
    intro y
    exact hall y (Finset.mem_univ y)
  exact ⟨F, hF.1, hLdeg, hRdeg⟩

end Bipartite

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33
