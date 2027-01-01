/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Extremal

/-!
# Sharp bounds for collisions and words of weight 24

The bound allows repeated and zero columns. The same full-support code attains
both equalities.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry

open Finset

open scoped Classical in
theorem collisionExtrema :
    (∀ (C : Code) [Fintype C] (_d : Module.finrank (ZMod 2) C = 8)
      (_w : ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28),
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1 : ℤ) else 0) ≤ 4 ∧ 67 ≤ (univ.filter fun x : C => weight x.val = 24).card) ∧
    ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧
      (∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28) ∧
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1 : ℤ) else 0) = 4 ∧
      ∀ [Fintype C], (univ.filter fun x : C => weight x.val = 24).card = 67 := by
  obtain ⟨C, h⟩ : ∃ C : Code, C = Sharp.generator.range := ⟨_, rfl⟩
  have sc : Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C := by
    rw [h]; exact Sharp.spec
  refine ⟨fun D _ d w => PairEnergy.pair_and_central D d w, C, sc.1, sc.2.1, sc.2.2, ?_, ?_⟩
  · exact (Sharp.attain C h).1
  · intro _
    exact (Sharp.attain C h).2

end LeanPool.ColumnGeometry
