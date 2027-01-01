/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.Replay.RawOrder.Specification
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-! # Bounded checks of the original bracket table -/

namespace Hilbert16.Certificate

/-- Neighbor separation for one consecutive block of the witness table. -/
public theorem separate_neighbors_160 : CheckedSpan RawNeighborsSeparate 160 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawNeighborsSeparate
  all_goals
    as_aux_lemma => exact rawNeighborsSeparate_at _

/-- Neighbor separation for one consecutive block of the witness table. -/
public theorem separate_neighbors_168 : CheckedSpan RawNeighborsSeparate 168 8 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawNeighborsSeparate
  all_goals
    as_aux_lemma => exact rawNeighborsSeparate_at _

/-- Neighbor separation for one consecutive block of the witness table. -/
public theorem separate_neighbors_176 : CheckedSpan RawNeighborsSeparate 176 6 := by
  unfold CheckedSpan
  intro index
  fin_cases index <;> unfold RawNeighborsSeparate
  all_goals
    as_aux_lemma => exact rawNeighborsSeparate_at _

end Hilbert16.Certificate
