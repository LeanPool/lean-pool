/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Ring

/-! # Database of Ring Theory logic entry 000484 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000484`: *"ring is division ring `<==>` has Units $R\setminus\{0\}$."* -/
@[dart_ring_theorem]
theorem T484 : P2 R ↔ units R = Set.univ \ {0} := by
  constructor
  · intro h
    have := h.nontrivial
    ext x
    simp only [units, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and]
    refine ⟨fun hu hx => ?_, h.forall_isUnit x⟩
    rw [hx, isUnit_zero_iff] at hu
    exact zero_ne_one hu
  · intro h
    have key : ∀ x : R, IsUnit x ↔ x ≠ 0 := by
      intro x
      have : x ∈ units R ↔ x ∈ Set.univ \ ({0} : Set R) := h ▸ Iff.rfl
      simpa [units] using this
    have hnt : (0 : R) ≠ 1 := fun h01 => (key 0).mp (isUnit_zero_iff.mpr h01) rfl
    exact ⟨⟨0, 1, hnt⟩, fun a ha => (key a).mpr ha⟩

end DartLean
