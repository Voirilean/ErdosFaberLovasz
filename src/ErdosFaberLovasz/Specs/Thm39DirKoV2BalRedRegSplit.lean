import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

/-!
# Split interface for `RegPrepV2Statement` (Sections 5.1--5.2 vs. Section 5.3)

Separates:
1. `RegPartV2Statement` (Sections 5.1--5.2): refined `L * P.p` base partition,
   coarse robust `(ν/4, 3τ)`-outexpander `R0`, dense reservoir `H2`, shared
   cluster cover `(cl, exc, W)`, `rp` edge-disjoint superregular slices `G0` along
   `liftPerm σ0`, shift assignments `rShift`, and the color-balanced remaining
   digraph `D_rem` on `W` for every `v ∈ exc`.
2. `RegPoolV2Statement` (Section 5.3): given any `RegPartCertV2`, selects bridge
   witnesses `(ℓ, c, x)` and pairwise disjoint red reservoirs `Hred ⊆ D_rem`
   satisfying all bridge, degree, and capacity bounds, yielding `RegPrepCertV2`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedRegSplit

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
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

/-- Intermediate certificate at the end of Section 5.2, with shared `(cl, exc, W)`,
`rp` edge-disjoint superregular slices `G0`, and a remaining digraph `D_rem`
containing color-balanced out/in-neighborhoods into `W` for every exceptional vertex. -/
structure RegPartCertV2 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (α τ ν η : ℝ) (r : ℕ) (P : S5Params) (m_min : ℕ) where
  rp : ℕ
  hrp : 0 < rp
  kap : ℕ
  hkap : 0 < kap
  m : ℕ
  hm0 : 16 ≤ m
  hm_min : m_min ≤ m
  hm_even : 2 ∣ m
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)| ≤ 1
  hkap_lb : 2 ≤ (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)
  hrp_small : 16 * ((rp + 1 : ℕ) : ℝ) ≤ balDH2 α ν η P * ((m / 2 : ℕ) : ℝ)
  L : ℕ
  hL3 : 3 ≤ L
  hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ)
  hk_small : ((L * P.p : ℕ) : ℝ) ≤
    (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * (m : ℝ)
  base : Fin (L * P.p) → Finset V
  hbase_disj : ∀ a b : Fin (L * P.p), a ≠ b → Disjoint (base a) (base b)
  R0 : Finset (Fin L × Fin L)
  hR0_loop : IsLooplessDigraph R0
  hR0_deg : ∀ u : Fin L,
    (3 * α / 4) * (L : ℝ) ≤ (dOut R0 u : ℝ) ∧
    (3 * α / 4) * (L : ℝ) ≤ (dIn R0 u : ℝ)
  hR0_exp : IsRobustOutExpander (ν / 4) (3 * τ) R0
  H2 : Finset (V × V)
  hH2sub : H2 ⊆ D
  hH2_base : ∀ e ∈ R0, ∀ a b : Fin P.p,
    ∀ A ⊆ base (finProdFinEquiv (e.1, a)), ∀ B ⊆ base (finProdFinEquiv (e.2, b)),
    A.card = m / 2 → B.card = m / 2 →
    balDH2 α ν η P * ((m / 2 : ℕ) : ℝ) ^ 2 ≤ ((pairPart H2 A B).card : ℝ)
  cl : Fin (L * P.p) → Finset V
  hcl_base : ∀ j : Fin (L * P.p), cl j ⊆ base j
  hcard : ∀ j : Fin (L * P.p), (cl j).card = m
  W : Fin (L * P.p) → Finset V
  hWsub : ∀ j : Fin (L * P.p), W j ⊆ cl j
  hWcard : ∀ j : Fin (L * P.p), (W j).card = m / 2
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin (L * P.p), v ∉ cl j
  hexc_nonempty : exc.Nonempty
  hexc_small : (exc.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  hexc_cap : ∃ D_cap : ℕ,
    (D_cap : ℝ) ≤ min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ)) ∧
    16 * (exc.card * kap) ≤ L * (m / 2) * D_cap
  σ0 : Fin rp → Equiv.Perm (Fin L)
  hσ0 : ∀ i : Fin rp, ∀ c : Fin L, (c, σ0 i c) ∈ R0
  hσ0_single : ∀ i : Fin rp, ∀ c : Fin (L * P.p), permOrbit (liftPerm (σ0 i)) c = Finset.univ
  rShift : Fin rp → Fin P.p
  G0 : Fin rp → Finset (V × V)
  hG0sub : ∀ i : Fin rp, G0 i ⊆ D
  hG0Nonred : ∀ i : Fin rp, ∀ a ∈ G0 i,
    ∃ j : Fin (L * P.p), a.1 ∈ cl j ∧ a.2 ∈ cl (liftPerm (σ0 i) j)
  hG0Sup : ∀ i : Fin rp, ∀ j : Fin (L * P.p),
    IsSuperregular P.epsBal P.β₁ (pairPart (G0 i) (cl j) (cl (liftPerm (σ0 i) j)))
      (cl j) (cl (liftPerm (σ0 i) j))
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (G0 i) (G0 j)
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (G0 i) H2
  D_rem : Finset (V × V)
  hD_rem_sub : D_rem ⊆ D
  hD_rem_disjG0 : ∀ i : Fin rp, Disjoint (G0 i) D_rem
  hD_rem_disjH2 : Disjoint D_rem H2
  hD_rem_out_color : ∀ v ∈ exc, ∀ a : Fin P.p,
    (Finset.univ.filter (fun i : Fin rp => finRotate P.p (rShift i) = a)).card * kap ≤
      (D_rem.filter (fun e => e.1 = v ∧
        e.2 ∈ (Finset.univ.image (fun c : Fin L => finProdFinEquiv (c, a))).biUnion W)).card
  hD_rem_in_color : ∀ v ∈ exc, ∀ a : Fin P.p,
    (Finset.univ.filter (fun i : Fin rp => rShift i = a)).card * kap ≤
      (D_rem.filter (fun e => e.2 = v ∧
        e.1 ∈ (Finset.univ.image (fun c : Fin L => finProdFinEquiv (c, a))).biUnion W)).card

/-- **Child 1 (Sections 5.1--5.2)**: construct `RegPartCertV2`. -/
def RegPartV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RegPartCertV2 V D α τ ν η r P m_min)

/-- **Child 2 (Section 5.3)**: from any `RegPartCertV2`, construct bridge
witnesses `(ℓ, c, x)` and pairwise disjoint red reservoirs `Hred ⊆ D_rem`
satisfying all degree and capacity bounds, yielding `RegPrepCertV2`. -/
def RegPoolV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RegPartCertV2 V D α τ ν η r P m_min →
      Nonempty (RegPrepCertV2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedRegSplit
