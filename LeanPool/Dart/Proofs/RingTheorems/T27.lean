/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def

import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent

/-! # Database of Ring Theory logic entry 000027 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000027`: semiprimitive ⟹ semiprime.

`P6 R` is `Ring.jacobson R = ⊥`; `P11 R` is the elementwise form of semiprimeness,
`∀ a, (∀ r, a * r * a = 0) → a = 0`.

Proof: if `a * r * a = 0` for every `r`, then for any `y z : R` the element `n := y * a * z`
squares to zero (`n * n = y * (a * (z * y) * a) * z = 0`), so `1 + n` is a unit with inverse
`1 - n`. By the symmetric characterization of the Jacobson radical
(`mem_jacobson_iff_isUnit`, proved in `DartLean.Slop.Radicals.JacobsonIdempotent`), this says
exactly `a ∈ Ring.jacobson R`, which is `⊥` by hypothesis, so `a = 0`. -/
@[dart_ring_theorem]
theorem T27 : P6 R → P11 R := by
  dsimp [P6, P11]
  intro hJ a ha
  have haJ : a ∈ Ring.jacobson R := by
    rw [mem_jacobson_iff_isUnit]
    intro y z
    set n : R := y * a * z with hn
    have hsq : n * n = 0 := by
      have h0 : a * (z * y) * a = 0 := ha (z * y)
      calc n * n = y * (a * (z * y) * a) * z := by rw [hn]; noncomm_ring
        _ = 0 := by rw [h0]; noncomm_ring
    refine ⟨⟨1 + n, 1 - n, ?_, ?_⟩, rfl⟩
    · have : (1 + n) * (1 - n) = 1 - n * n := by noncomm_ring
      rw [this, hsq, sub_zero]
    · have : (1 - n) * (1 + n) = 1 - n * n := by noncomm_ring
      rw [this, hsq, sub_zero]
  rw [hJ, Ideal.mem_bot] at haJ
  exact haJ

end DartLean
