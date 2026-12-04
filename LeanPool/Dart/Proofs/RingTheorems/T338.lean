/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P128.Def

/-! # Database of Ring Theory logic entry 000338 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000338`: commutative + semiprimitive ⟹ rad-nil.

`P6` says `J(R) = ⊥`; `P128` says the underlying set of `J(R)` is exactly the set of nilpotent
elements.  For a commutative ring `nilradical R ≤ Ring.jacobson R`
(`nilradical_le_jacobson`), so `J(R) = ⊥` forces every nilpotent element to be `0`, and
conversely `0` is nilpotent — giving the set equality with no extra hypotheses. -/
theorem T338_aux {R : Type*} [CommRing R] (hj : Ring.jacobson R = ⊥) :
    (Ring.jacobson R : Set R) = {x : R | IsNilpotent x} := by
  have h1 : ∀ x : R, x ∈ Ring.jacobson R ↔ IsNilpotent x := by
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ nilradical_le_jacobson R (mem_nilradical.mpr hx)⟩
    rw [hj, Ideal.mem_bot] at hx
    exact hx ▸ IsNilpotent.zero
  ext x
  simpa using h1 x

@[dart_ring_theorem]
theorem T338 : P1 R ∧ P6 R → P128 R := by
  dsimp [P1, P6, P128]
  rintro ⟨hcomm, hj⟩
  exact ⟨hcomm, @T338_aux R (@IsMulCommutative.instCommRing R _ hcomm) hj⟩

end DartLean
