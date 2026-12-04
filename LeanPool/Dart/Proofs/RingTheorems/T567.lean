/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000567 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000567`: *"ring is local AND ring is nil radical `===>` ring is strongly
`π`-regular."*

All three properties are `SymmetricRingProperty`s and all three occurrences carry DART side code
`0`, so no sidedness is involved. (`P45`'s left/right symmetry is Dischinger's theorem, already
proved in `P45/Def.lean`, so the elementwise witness produced below is enough on either side.)

**Proof.** Let `x : R`. In a local ring `x` is either a unit or a non-unit, and a non-unit lies in
`J(R)` (`IsLocalRing.mem_jacobson_of_not_isUnit`, from
    `DartLean/Slop/Radicals/LocalRingBasic.lean`, the
noncommutative form of `IsLocalRing.ringJacobson_eq_maximalIdeal`), hence is nilpotent by the "nil
radical" hypothesis `P22`. So:

* `x` a unit: take `n = 1`, `y = x⁻¹`, giving `x = x² · x⁻¹`;
* `x` nilpotent, say `xᵐ = 0`: take `n = max m 1 > 0` and `y = 0`, giving `xⁿ = 0 = xⁿ⁺¹ · 0`.

In fact the proof shows something slightly stronger than DART's rule: in such a ring every element
is either a unit or nilpotent (a "local ring with nil maximal ideal"), which is the standard
source of strong `π`-regularity here. -/
@[dart_ring_theorem]
theorem T567 : P23 R ∧ P22 R → P45 R := by
  dsimp only [P23, P22, P45, SymmetricRingProperty.coe_apply]
  rintro ⟨hloc, hnil⟩
  intro x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    refine ⟨1, (↑u⁻¹ : R), one_pos, ?_⟩
    rw [pow_one, pow_succ, pow_one, mul_assoc, u.mul_inv, mul_one]
  · have hxJ : (x : R) ∈ Ring.jacobson R :=
      @IsLocalRing.mem_jacobson_of_not_isUnit R _ hloc x hx
    obtain ⟨m, hm⟩ := hnil x hxJ
    refine ⟨max m 1, 0, lt_of_lt_of_le one_pos (le_max_right m 1), ?_⟩
    have hpow : x ^ max m 1 = 0 := by
      rw [show max m 1 = m + (max m 1 - m) by omega, pow_add, hm, zero_mul]
    rw [hpow, mul_zero]

end DartLean
