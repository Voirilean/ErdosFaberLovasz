import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import Mathlib.Combinatorics.SimpleGraph.Subgraph

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuAmbient

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

section MapHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private def valEmb (P : Finset V) : {x : V // x ∈ P} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma crossDensity_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (A B : Finset {x : V // x ∈ P})
    [DecidableRel (G.induce (P : Set V)).Adj] :
    crossDensity G (A.map (valEmb P)) (B.map (valEmb P)) =
      crossDensity (G.induce (P : Set V)) A B := by
  classical
  simp only [crossDensity, Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  have heq :
      G.neighborFinset x.1 ∩ B.map (valEmb P) =
        ((G.induce (P : Set V)).neighborFinset x ∩ B).map (valEmb P) := by
    ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_map, valEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hadj, ⟨z, hz, rfl⟩⟩
      exact ⟨z, ⟨hadj, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hadj, hz⟩, rfl⟩
      exact ⟨hadj, z, hz, rfl⟩
  change (G.neighborFinset x.1 ∩ B.map (valEmb P)).card = _
  rw [heq, Finset.card_map]

private lemma irregularPair_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (ρ : ℝ) (A B : Finset {x : V // x ∈ P})
    [DecidableRel (G.induce (P : Set V)).Adj] :
    irregularPair G ρ (A.map (valEmb P)) (B.map (valEmb P)) ↔
      irregularPair (G.induce (P : Set V)) ρ A B := by
  classical
  constructor
  · rintro ⟨X, hXA, Y, hYB, hXc, hYc, hbad⟩
    let X' : Finset {x : V // x ∈ P} := A.filter (fun v => v.1 ∈ X)
    let Y' : Finset {x : V // x ∈ P} := B.filter (fun v => v.1 ∈ Y)
    have hXmap : X'.map (valEmb P) = X := by
      ext v
      simp only [X', Finset.mem_map, Finset.mem_filter, valEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u, ⟨_, huX⟩, rfl⟩; exact huX
      · intro hvX
        have hvA := hXA hvX
        rw [Finset.mem_map] at hvA
        rcases hvA with ⟨u, huA, rfl⟩
        exact ⟨u, ⟨huA, hvX⟩, rfl⟩
    have hYmap : Y'.map (valEmb P) = Y := by
      ext v
      simp only [Y', Finset.mem_map, Finset.mem_filter, valEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u, ⟨_, huY⟩, rfl⟩; exact huY
      · intro hvY
        have hvB := hYB hvY
        rw [Finset.mem_map] at hvB
        rcases hvB with ⟨u, huB, rfl⟩
        exact ⟨u, ⟨huB, hvY⟩, rfl⟩
    refine ⟨X', Finset.filter_subset _ _, Y', Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · rw [← hXmap, Finset.card_map, Finset.card_map] at hXc; exact hXc
    · rw [← hYmap, Finset.card_map, Finset.card_map] at hYc; exact hYc
    · rw [← hXmap, ← hYmap, crossDensity_induce, crossDensity_induce] at hbad; exact hbad
  · rintro ⟨X', hXA, Y', hYB, hXc, hYc, hbad⟩
    refine ⟨X'.map (valEmb P), Finset.map_subset_map.mpr hXA,
            Y'.map (valEmb P), Finset.map_subset_map.mpr hYB, ?_, ?_, ?_⟩
    · simpa [Finset.card_map] using hXc
    · simpa [Finset.card_map] using hYc
    · rw [crossDensity_induce, crossDensity_induce]; exact hbad

private def pushPartition (P : Finset V) (R : Finpartition (univ : Finset {x : V // x ∈ P})) :
    Finpartition P where
  parts := R.parts.map ⟨Finset.map (valEmb P), Finset.map_injective _⟩
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_map] at hA hB
    rcases hA with ⟨A', hA', rfl⟩
    rcases hB with ⟨B', hB', rfl⟩
    have hne : A' ≠ B' := fun h => hAB (by rw [h])
    have hdisj : Disjoint A' B' := R.supIndep.pairwiseDisjoint hA' hB' hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hxA hxB
    simp only [Function.Embedding.coeFn_mk, Finset.mem_map, valEmb] at hxA hxB
    rcases hxA with ⟨u, huA, rfl⟩
    rcases hxB with ⟨v, hvB, huv⟩
    have : u = v := Subtype.ext huv.symm
    exact hdisj huA (this ▸ hvB)
  sup_parts := by
    ext x
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, id_eq]
    constructor
    · rintro ⟨A, ⟨A', _, rfl⟩, hxA⟩
      rw [Finset.mem_map] at hxA
      rcases hxA with ⟨u, _, rfl⟩
      exact u.2
    · intro hxP
      have hmem : (⟨x, hxP⟩ : {y : V // y ∈ P}) ∈ R.parts.sup id := by
        rw [R.sup_parts]; exact Finset.mem_univ _
      rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hmem
      rcases hmem with ⟨A', hA', huA⟩
      exact ⟨A'.map (valEmb P), ⟨A', hA', rfl⟩, Finset.mem_map.mpr ⟨⟨x, hxP⟩, huA, rfl⟩⟩
  not_bot_mem := by
    intro hbot
    rw [Finset.mem_map] at hbot
    rcases hbot with ⟨A', hA', hA'bot⟩
    have hA'empty : A' = ∅ := by
      rw [Finset.bot_eq_empty] at hA'bot
      exact Finset.map_eq_empty.mp hA'bot
    exact R.not_bot_mem (by rwa [Finset.bot_eq_empty, ← hA'empty])

end MapHelpers

section InitialPartition

variable {V : Type*} [DecidableEq V]

private lemma card_large_overlaps (F : Finset (Finset V)) (P : Finset V) (D r : ℕ) (ω : ℝ)
    (hD : 0 < D) (hω : 0 < ω)
    (hmult : ∀ x, (F.filter fun Q => x ∈ Q).card ≤ r)
    (hP : P.card ≤ 2 * D) :
    (F.filter fun Q => ω * D < ((P ∩ Q).card : ℝ)).card ≤ Nat.floor (2 * (r : ℝ) / ω) := by
  let L := F.filter fun Q => ω * D < ((P ∩ Q).card : ℝ)
  have h1 : (L.card : ℝ) * (ω * D) ≤ ∑ Q ∈ L, ((P ∩ Q).card : ℝ) := by
    calc (L.card : ℝ) * (ω * D)
        = ∑ _Q ∈ L, (ω * D) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Q ∈ L, ((P ∩ Q).card : ℝ) := by
          apply Finset.sum_le_sum
          intro Q hQ
          exact le_of_lt (Finset.mem_filter.mp hQ).2
  have h2 : ∑ Q ∈ L, ((P ∩ Q).card : ℝ) ≤ (P.card : ℝ) * (r : ℝ) := by
    have hnat : ∑ Q ∈ L, (P ∩ Q).card ≤ P.card * r := by
      have hswap : ∑ Q ∈ L, (P ∩ Q).card = ∑ x ∈ P, (L.filter fun Q => x ∈ Q).card := by
        calc ∑ Q ∈ L, (P ∩ Q).card
            = ∑ Q ∈ L, ∑ x ∈ P, (if x ∈ Q then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro Q _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1
          _ = ∑ x ∈ P, ∑ Q ∈ L, (if x ∈ Q then 1 else 0) := Finset.sum_comm
          _ = ∑ x ∈ P, (L.filter fun Q => x ∈ Q).card := by
              apply Finset.sum_congr rfl
              intro x _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hswap]
      calc ∑ x ∈ P, (L.filter fun Q => x ∈ Q).card
          ≤ ∑ _x ∈ P, r := by
            apply Finset.sum_le_sum
            intro x _
            have hsub : L.filter (fun Q => x ∈ Q) ⊆ F.filter (fun Q => x ∈ Q) :=
              Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            exact (Finset.card_le_card hsub).trans (hmult x)
        _ = P.card * r := by simp [Finset.sum_const]
    exact_mod_cast hnat
  have h3 : (P.card : ℝ) * (r : ℝ) ≤ 2 * (D : ℝ) * (r : ℝ) := by
    have hP' : (P.card : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hP
    exact mul_le_mul_of_nonneg_right hP' (Nat.cast_nonneg r)
  have hle : (L.card : ℝ) ≤ 2 * (r : ℝ) / ω := by
    rw [le_div_iff₀ hω]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hcomb : (L.card : ℝ) * ω * (D : ℝ) ≤ 2 * (r : ℝ) * (D : ℝ) := by linarith
    exact le_of_mul_le_mul_right hcomb hDpos
  exact Nat.le_floor hle

private lemma exists_initial_partition (P : Finset V) (L : Finset (Finset V)) (k : ℕ) (hk : 0 < k) :
    ∃ Q₀ : Finpartition (univ : Finset {x : V // x ∈ P}),
      Q₀.parts.card ≤ k + 2 ^ L.card ∧
      (∀ C ∈ Q₀.parts, C.card ≤ P.card / k + 1) ∧
      (∀ C ∈ Q₀.parts, ∀ Q ∈ L,
        C.map (valEmb P) ⊆ Q ∨ Disjoint (C.map (valEmb P)) Q) := by
  classical
  let V' := {x : V // x ∈ P}
  let c : ℕ := P.card / k + 1
  have hc_pos : 0 < c := Nat.succ_pos _
  let sig : V' → Finset (Finset V) := fun x => L.filter (fun Q => x.1 ∈ Q)
  let atom : Finset (Finset V) → Finset V' := fun S => univ.filter (fun x => sig x = S)
  let rankInAtom : V' → ℕ := fun x =>
    ((atom (sig x)).equivFin.toFun ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val
  let key : V' → Finset (Finset V) × ℕ := fun x => (sig x, rankInAtom x / c)
  let keys : Finset (Finset (Finset V) × ℕ) := univ.image key
  let fiber : Finset (Finset V) × ℕ → Finset V' := fun p => univ.filter (fun x => key x = p)
  let Q₀ : Finpartition (univ : Finset V') :=
    { parts := keys.image fiber
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_image] at hA hB
        rcases hA with ⟨p₁, _, rfl⟩
        rcases hB with ⟨p₂, _, rfl⟩
        have hpne : p₁ ≠ p₂ := fun h => hAB (by rw [h])
        dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [fiber, Finset.mem_filter] at hx1 hx2
        exact hpne (hx1.2.symm.trans hx2.2)
      sup_parts := by
        ext x
        simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_univ, iff_true, id_eq]
        refine ⟨fiber (key x), ⟨key x, Finset.mem_image_of_mem key (Finset.mem_univ x), rfl⟩, ?_⟩
        simp [fiber]
      not_bot_mem := by
        intro hbot
        rw [Finset.mem_image] at hbot
        rcases hbot with ⟨p, hp, hpe⟩
        rw [Finset.mem_image] at hp
        rcases hp with ⟨x, _, rfl⟩
        have hx : x ∈ fiber (key x) := by simp [fiber]
        rw [Finset.bot_eq_empty] at hpe
        rw [hpe] at hx
        exact Finset.not_mem_empty x hx }
  refine ⟨Q₀, ?_, ?_, ?_⟩
  · have hparts_le : Q₀.parts.card ≤ keys.card := Finset.card_image_le
    have hkeys_sub : keys ⊆ L.powerset.biUnion (fun S =>
        (Finset.range ((atom S).card / c + 1)).image (fun j => (S, j))) := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨x, _, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨sig x, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      rw [Finset.mem_image]
      refine ⟨rankInAtom x / c, ?_, rfl⟩
      rw [Finset.mem_range]
      have hlt : rankInAtom x < (atom (sig x)).card :=
        ((atom (sig x)).equivFin.toFun ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hlt))
    have hkeys_card : keys.card ≤ k + 2 ^ L.card := by
      calc keys.card
          ≤ (L.powerset.biUnion (fun S =>
              (Finset.range ((atom S).card / c + 1)).image (fun j => (S, j)))).card :=
            Finset.card_le_card hkeys_sub
        _ ≤ ∑ S ∈ L.powerset,
              ((Finset.range ((atom S).card / c + 1)).image (fun j => (S, j))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ S ∈ L.powerset, ((atom S).card / c + 1) := by
            apply Finset.sum_le_sum
            intro S _
            exact (Finset.card_image_le).trans (by simp)
        _ = (∑ S ∈ L.powerset, (atom S).card / c) + L.powerset.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ (∑ S ∈ L.powerset, (atom S).card) / c + 2 ^ L.card := by
            rw [Finset.card_powerset]
            apply Nat.add_le_add_right
            have hmul : (∑ S ∈ L.powerset, (atom S).card / c) * c ≤
                ∑ S ∈ L.powerset, (atom S).card := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun S _ => Nat.div_mul_le_self _ _
            exact (Nat.le_div_iff_mul_le hc_pos).mpr hmul
        _ ≤ P.card / c + 2 ^ L.card := by
            apply Nat.add_le_add_right
            apply Nat.div_le_div_right
            have hsum_atoms : ∑ S ∈ L.powerset, (atom S).card = Fintype.card V' := by
              rw [← Finset.card_univ]
              rw [← Finset.card_biUnion]
              · congr 1
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_powerset, atom, Finset.mem_filter,
                  Finset.mem_univ, true_and, iff_true]
                exact ⟨sig x, Finset.filter_subset _ _, rfl⟩
              · intro S₁ _ S₂ _ hne
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                simp only [atom, Finset.mem_filter] at hx1 hx2
                exact hne (hx1.2.symm.trans hx2.2)
            rw [hsum_atoms, Fintype.card_coe]
        _ ≤ k + 2 ^ L.card := by
            apply Nat.add_le_add_right
            have hlt : P.card < c * k := by
              dsimp [c]
              have := Nat.lt_div_mul_add hk (a := P.card)
              nlinarith
            exact le_of_lt ((Nat.div_lt_iff_lt_mul hc_pos).mpr (by linarith))
    exact hparts_le.trans hkeys_card
  · intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨⟨S, j⟩, _, rfl⟩
    have hcard : (fiber (S, j)).card ≤ (Finset.range c).card := by
      apply Finset.card_le_card_of_injOn (fun x => rankInAtom x % c)
      · intro x _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hc_pos)
      · intro x hx y hy hmod
        simp only [Finset.mem_coe, fiber, Finset.mem_filter, key, Prod.mk.injEq] at hx hy
        have hdiv_eq : rankInAtom x / c = rankInAtom y / c := hx.2.2.trans hy.2.2.symm
        have hrank_eq : rankInAtom x = rankInAtom y := by
          dsimp only at hmod
          rw [← Nat.div_add_mod (rankInAtom x) c, ← Nat.div_add_mod (rankInAtom y) c,
            hdiv_eq, hmod]
        have hx_atom : x ∈ atom S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1⟩
        have hy_atom : y ∈ atom S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2.1⟩
        have hval_eq :
            ((atom S).equivFin ⟨x, hx_atom⟩).val = ((atom S).equivFin ⟨y, hy_atom⟩).val := by
          have hrx : rankInAtom x = ((atom S).equivFin ⟨x, hx_atom⟩).val := by
            dsimp [rankInAtom]
            cases hx.2.1
            rfl
          have hry : rankInAtom y = ((atom S).equivFin ⟨y, hy_atom⟩).val := by
            dsimp [rankInAtom]
            cases hy.2.1
            rfl
          rw [← hrx, ← hry, hrank_eq]
        have heq_sub : (⟨x, hx_atom⟩ : {z : V' // z ∈ atom S}) = ⟨y, hy_atom⟩ :=
          (atom S).equivFin.injective (Fin.ext hval_eq)
        exact congrArg Subtype.val heq_sub
    simpa [c] using hcard
  · intro C hC Q hQL
    rw [Finset.mem_image] at hC
    rcases hC with ⟨⟨S, j⟩, _, rfl⟩
    by_cases hQS : Q ∈ S
    · left
      intro v hv
      rw [Finset.mem_map] at hv
      rcases hv with ⟨x, hx, rfl⟩
      simp only [fiber, Finset.mem_filter, key, Prod.mk.injEq] at hx
      have hQsig : Q ∈ sig x := hx.2.1.symm ▸ hQS
      exact (Finset.mem_filter.mp hQsig).2
    · right
      rw [Finset.disjoint_left]
      intro v hvC hvQ
      rw [Finset.mem_map] at hvC
      rcases hvC with ⟨x, hx, rfl⟩
      simp only [fiber, Finset.mem_filter, key, Prod.mk.injEq] at hx
      have hQsig : Q ∈ sig x := Finset.mem_filter.mpr ⟨hQL, hvQ⟩
      rw [hx.2.1] at hQsig
      exact hQS hQsig

end InitialPartition

theorem ambient_regular_partitions (hreg : RegularRefinementTheorem) :
    AmbientRegularPartitionsTheorem := by
  intro ρ ω hρ0 hρ1 hω r k hk
  let M : ℕ := Nat.floor (2 * (r : ℝ) / ω)
  let m₀ : ℕ := k + 2 ^ M
  have hm₀ : 1 ≤ m₀ := Nat.le_trans hk (Nat.le_add_right k (2 ^ M))
  obtain ⟨K₀, hK₀⟩ := hreg ρ hρ0 hρ1 m₀ hm₀
  refine ⟨max K₀ 1, by omega, ?_⟩
  intro V _ _ G _ F D hD hmult hPsize P hP
  classical
  let L : Finset (Finset V) := F.filter (fun Q => ω * D < ((P ∩ Q).card : ℝ))
  have hL_card : L.card ≤ M := card_large_overlaps F P D r ω hD hω hmult (hPsize P hP)
  obtain ⟨Q₀, hQ₀_card, hQ₀_size, hQ₀_ref⟩ := exists_initial_partition P L k hk
  have hQ₀_m₀ : Q₀.parts.card ≤ m₀ := by
    calc Q₀.parts.card
        ≤ k + 2 ^ L.card := hQ₀_card
      _ ≤ k + 2 ^ M := Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hL_card) k
  let G' : SimpleGraph {x : V // x ∈ P} := G.induce (P : Set V)
  obtain ⟨R', hR'le, hR'card, hR'irreg⟩ := hK₀ {x : V // x ∈ P} G' Q₀ hQ₀_m₀
  refine ⟨pushPartition P R', ?_, ?_, ?_, ?_⟩
  · -- Parts count ≤ max K₀ 1
    simpa [pushPartition] using hR'card.trans (le_max_left K₀ 1)
  · -- Part size ≤ P.card / k + 1
    intro A hA
    simp only [pushPartition, Finset.mem_map, Function.Embedding.coeFn_mk] at hA
    rcases hA with ⟨A', hA', rfl⟩
    obtain ⟨C', hC'mem, hA'C'⟩ := hR'le hA'
    rw [Finset.card_map]
    exact (Finset.card_le_card hA'C').trans (hQ₀_size C' hC'mem)
  · -- Refinement of large-overlap pieces Q ∈ F
    intro A hA Q hQF hQov
    have hQL : Q ∈ L := Finset.mem_filter.mpr ⟨hQF, hQov⟩
    simp only [pushPartition, Finset.mem_map, Function.Embedding.coeFn_mk] at hA
    rcases hA with ⟨A', hA', rfl⟩
    obtain ⟨C', hC'mem, hA'C'⟩ := hR'le hA'
    have hsub : A'.map (valEmb P) ⊆ C'.map (valEmb P) := Finset.map_subset_map.mpr hA'C'
    rcases hQ₀_ref C' hC'mem Q hQL with hCsub | hCdisj
    · exact Or.inl (hsub.trans hCsub)
    · exact Or.inr (Finset.disjoint_of_subset_left hsub hCdisj)
  · -- Irregular pair mass ≤ ρ * (P.card : ℝ)^2
    have hsum_eq :
        (∑ e ∈ ((pushPartition P R').parts ×ˢ (pushPartition P R').parts).filter
            (fun e => irregularPair G ρ e.1 e.2), (e.1.card : ℝ) * e.2.card) =
        (∑ e ∈ (R'.parts ×ˢ R'.parts).filter
            (fun e => irregularPair G' ρ e.1 e.2), (e.1.card : ℝ) * e.2.card) := by
      symm
      apply Finset.sum_bij (fun e _ => (e.1.map (valEmb P), e.2.map (valEmb P)))
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_product, pushPartition, Finset.mem_map,
          Function.Embedding.coeFn_mk] at he ⊢
        refine ⟨⟨⟨e.1, he.1.1, rfl⟩, ⟨e.2, he.1.2, rfl⟩⟩, ?_⟩
        exact (irregularPair_induce_iff G P ρ e.1 e.2).mpr he.2
      · intro e₁ _ e₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Finset.map_injective (valEmb P) heq.1)
          (Finset.map_injective (valEmb P) heq.2)
      · rintro ⟨A, B⟩ he
        simp only [Finset.mem_filter, Finset.mem_product, pushPartition, Finset.mem_map,
          Function.Embedding.coeFn_mk] at he
        rcases he.1.1 with ⟨A', hA', rfl⟩
        rcases he.1.2 with ⟨B', hB', rfl⟩
        refine ⟨(A', B'), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hA', hB'⟩, (irregularPair_induce_iff G P ρ A' B').mp he.2⟩
      · intro e _
        simp [Finset.card_map]
    rw [hsum_eq]
    have hcard_eq : (Fintype.card {x : V // x ∈ P} : ℝ) = (P.card : ℝ) := by
      exact_mod_cast Fintype.card_coe P
    rw [← hcard_eq]
    exact hR'irreg

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuAmbient
