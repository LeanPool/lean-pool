/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def

/-! # Database of Ring Theory logic entry 000039 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000039`: a strongly regular ring is strongly π-regular.

`P12` (strongly regular) is von Neumann regular together with `IsReduced`; `P45` (strongly
π-regular) asks that for every `x` some `xⁿ` lies in `xⁿ⁺¹ R`. Here the descending chain
`xR ⊇ x²R ⊇ …` already stops at the first step, `n = 1`.

Regularity gives `a` with `x = x * a * x`. Put `d := x - x * x * a`. Then

  `d * x = x * x - x * x * a * x = x * x - x * (x * a * x) = x * x - x * x = 0`,

and expanding the right factor of `d * d` turns every summand into a multiple of `d * x`, so
`d * d = 0`. Reducedness (the second half of `P12`, and exactly where strong regularity is
stronger than plain von Neumann regularity) forces `d = 0`, i.e. `x ^ 1 = x ^ 2 * a`.

No appeal to Dischinger's theorem is needed: the witness is produced on the same side `P45`
is stated on. -/
@[dart_ring_theorem]
theorem T39 : P12 R → P45 R := by
  dsimp [P12, P45]
  rintro ⟨hreg, hred⟩ x
  obtain ⟨a, ha⟩ := hreg x
  have h1 : x * a * x = x := ha.symm
  refine ⟨1, a, Nat.one_pos, ?_⟩
  -- `key`: the "one-step" contraction `x * x * a * x = x * x`.
  have key : x * x * a * x = x * x := by
    rw [mul_assoc x x a, mul_assoc x (x * a) x, h1]
  -- `d * x = 0` where `d = x - x ^ 2 * a`.
  have hdx : (x - x * x * a) * x = 0 := by
    rw [sub_mul, key, sub_self]
  have hd2 : (x - x * x * a) * (x - x * x * a) = 0 := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hdx, zero_mul, zero_mul, sub_zero]
  have hd : x - x * x * a = 0 := hred.eq_zero _ ⟨2, by rw [pow_two]; exact hd2⟩
  have : x = x * x * a := sub_eq_zero.mp hd
  rw [pow_one, pow_two]
  exact this

end DartLean
