import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.BipartiteFactor

/-!
# Helper lemmas for red-edge slice attachment
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach

open scoped BigOperators

/-- Symmetric `(kap, D_bound)`-factor extraction for arcs oriented `B → A`. -/
theorem exists_bipartite_kap_factor_rev
    {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset V) (G : Finset (V × V))
    (hG : ∀ e ∈ G, e.2 ∈ A ∧ e.1 ∈ B)
    (kap dMin dMax D_bound : ℕ)
    (hkap_pos : 0 < kap) (hdMin : kap ≤ dMin)
    (hdegR : ∀ x ∈ A, dMin ≤ (G.filter (fun e => e.2 = x)).card)
    (hdegL : ∀ y ∈ B, (G.filter (fun e => e.1 = y)).card ≤ dMax)
    (hcap : kap * dMax ≤ dMin * D_bound) :
    ∃ H : Finset (V × V), H ⊆ G ∧
      (∀ x ∈ A, (H.filter (fun e => e.2 = x)).card = kap) ∧
      (∀ y ∈ B, (H.filter (fun e => e.1 = y)).card ≤ D_bound) := by
  classical
  let Grev : Finset (V × V) := G.image Prod.swap
  have hGrev : ∀ e ∈ Grev, e.1 ∈ A ∧ e.2 ∈ B := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact hG p hp
  have hswap_filter1 : ∀ (S : Finset (V × V)) (x : V),
      ((S.image Prod.swap).filter (fun e => e.1 = x)).card =
        (S.filter (fun e => e.2 = x)).card := by
    intro S x
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
      rcases he with ⟨⟨p, hp, rfl⟩, hx⟩
      exact ⟨by simpa using hp, hx⟩
    · intro e1 _ e2 _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_image] at hp ⊢
      exact ⟨p.swap, ⟨⟨p, hp.1, rfl⟩, hp.2⟩, Prod.swap_swap p⟩
  have hswap_filter2 : ∀ (S : Finset (V × V)) (y : V),
      ((S.image Prod.swap).filter (fun e => e.2 = y)).card =
        (S.filter (fun e => e.1 = y)).card := by
    intro S y
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
      rcases he with ⟨⟨p, hp, rfl⟩, hy⟩
      exact ⟨by simpa using hp, hy⟩
    · intro e1 _ e2 _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_image] at hp ⊢
      exact ⟨p.swap, ⟨⟨p, hp.1, rfl⟩, hp.2⟩, Prod.swap_swap p⟩
  obtain ⟨Hrev, hHrev_sub, hHrev_L, hHrev_R⟩ :=
    exists_bipartite_kap_factor A B Grev hGrev kap dMin dMax D_bound hkap_pos hdMin
      (fun x hx => by rw [hswap_filter1]; exact hdegR x hx)
      (fun y hy => by rw [hswap_filter2]; exact hdegL y hy)
      hcap
  refine ⟨Hrev.image Prod.swap, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp (hHrev_sub hp) with ⟨q, hq, hqp⟩
    rw [← hqp, Prod.swap_swap]
    exact hq
  · intro x hx
    rw [hswap_filter2]
    exact hHrev_L x hx
  · intro y hy
    rw [hswap_filter1]
    exact hHrev_R y hy

lemma card_filter_fst_in_le
    {V : Type} [DecidableEq V] (H : Finset (V × V)) (S : Finset V) (D : ℕ)
    (hdeg : ∀ y ∈ S, (H.filter (fun a => a.1 = y)).card ≤ D) :
    (H.filter (fun a => a.1 ∈ S)).card ≤ S.card * D := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (s := H.filter (fun a => a.1 ∈ S)) (fun a ha => (Finset.mem_filter.mp ha).2)]
  calc ∑ y ∈ S, ((H.filter (fun a => a.1 ∈ S)).filter (fun a => a.1 = y)).card
      = ∑ y ∈ S, (H.filter (fun a => a.1 = y)).card := by
          refine Finset.sum_congr rfl fun y hy => ?_
          congr 1
          ext a
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, h.2⟩
          · intro h; exact ⟨⟨h.1, h.2 ▸ hy⟩, h.2⟩
    _ ≤ ∑ _y ∈ S, D := Finset.sum_le_sum hdeg
    _ = S.card * D := by simp

lemma card_filter_snd_in_le
    {V : Type} [DecidableEq V] (H : Finset (V × V)) (S : Finset V) (D : ℕ)
    (hdeg : ∀ y ∈ S, (H.filter (fun a => a.2 = y)).card ≤ D) :
    (H.filter (fun a => a.2 ∈ S)).card ≤ S.card * D := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := S)
    (s := H.filter (fun a => a.2 ∈ S)) (fun a ha => (Finset.mem_filter.mp ha).2)]
  calc ∑ y ∈ S, ((H.filter (fun a => a.2 ∈ S)).filter (fun a => a.2 = y)).card
      = ∑ y ∈ S, (H.filter (fun a => a.2 = y)).card := by
          refine Finset.sum_congr rfl fun y hy => ?_
          congr 1
          ext a
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, h.2⟩
          · intro h; exact ⟨⟨h.1, h.2 ▸ hy⟩, h.2⟩
    _ ≤ ∑ _y ∈ S, D := Finset.sum_le_sum hdeg
    _ = S.card * D := by simp

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach
