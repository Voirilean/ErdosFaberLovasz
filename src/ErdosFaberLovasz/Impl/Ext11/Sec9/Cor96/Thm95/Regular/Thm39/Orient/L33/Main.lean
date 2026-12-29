import Mathlib
import ErdosFaberLovasz.Specs.Thm39OrientAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Flow
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.CutBound

/-!
# Lemma 3.3 of Kühn–Osthus (prescribed balanced degree sequence subdigraph)

This file assembles `ErdosFaberLovasz.Specs.Thm39OrientAux.Lemma33Statement`
from the abstract bipartite degree-constrained subgraph theorem
(`Flow.lean`) and the cut-condition verification (`CutBound.lean`).
-/

open scoped BigOperators

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Main

open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39OrientAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33

theorem lemma33 : Lemma33Statement := by
  intro α τ ν ε ξ hα0 hα1 hτ0 hτ1 hν0 hντ hτα hε0 hε1 hεν hξ0 hξν
  refine ⟨3, le_rfl, ?_⟩
  intro n hn3 V _ _ hcard D hloop hExp hdeg nplus nminus hplus hminus hsum
  have hnpos : 0 < n := by omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  have hcut := cut_condition (V := V) hcard hnpos D hloop α τ ν ε ξ
    hα0 hα1 hτ0 hτ1 hν0 hντ hτα hε0 hε1 hεν hξ0 hξν hExp hdeg
    nplus nminus hplus hminus hsum
  obtain ⟨F, hFsub, hFout, hFin⟩ :=
    exists_bipartite_degree_subgraph (X := V) (Y := V) D nplus nminus hsum (by
      intro S T
      have h := hcut S T
      simpa [crossCount] using h)
  refine ⟨F, hFsub, ?_, ?_⟩
  · intro v
    simpa [bdegL, dOut] using hFout v
  · intro v
    simpa [bdegR, dIn] using hFin v
