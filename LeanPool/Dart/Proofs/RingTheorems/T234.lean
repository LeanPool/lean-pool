/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.RingProperties.P10.Def

/-! # Database of Ring Theory logic entry 000234 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000234`: commutative + nonsingular ⟹ reduced.

DART states the nonsingularity hypothesis on the right (side code `3`); following this repo's
left-handed convention we formalize the left-handed reading `P73.left` (`Ideal R = Submodule R R`
    is
Mathlib's lattice of *left* ideals, and `leftAnnihilator {x} = {y | y * x = 0}` is the left
annihilator). `P1` and `P10` are `SymmetricRingProperty`s, so they take `R` directly. The
right-handed statement follows by instantiating at `Rᵐᵒᵖ`, and in any case a commutative ring is
its own opposite.

Proof: let `x` be nilpotent and pick the least `m` with `k * x ^ m = 0` for a chosen nonzero `k`
of an arbitrary nonzero ideal `K`. Then `z = k * x ^ (m - 1)` is nonzero, lies in `K` (using
commutativity to see `k * x ^ (m-1) = x ^ (m-1) * k ∈ K`), and satisfies `z * x = 0`, so it lies
in `leftAnnihilator {x} ⊓ K`. Hence `leftAnnihilator {x}` is an essential left ideal and
    nonsingularity forces
`x = 0`.

Note the argument uses commutativity only to place `k * x ^ j` back inside `K`. -/
@[dart_ring_theorem]
theorem T234 : P1 R ∧ P73.left R → P10 R := by
  rintro ⟨hcomm, hns⟩
  dsimp [P1, P73, P10] at hcomm hns ⊢
  classical
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨fun x hx => hns x ?_⟩
  intro K hK hcon
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨n, hn⟩ := hx
  have hex : ∃ m, k * x ^ m = 0 := ⟨n, by rw [hn, mul_zero]⟩
  set m := Nat.find hex with hm
  have hmspec : k * x ^ m = 0 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero, mul_one] at hmspec
    exact hk0 hmspec
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero
    hm0)).symm⟩
  have hjne : k * x ^ j ≠ 0 := Nat.find_min hex (by omega)
  have hmem : k * x ^ j ∈ leftAnnihilator {x} ⊓ K := by
    constructor
    · refine mem_leftAnnihilator_singleton.mpr ?_
      rw [mul_assoc, ← pow_succ, ← hj]
      exact hmspec
    · have : k * x ^ j = x ^ j • k := by
        rw [smul_eq_mul, mul_comm]
      rw [this]
      exact K.smul_mem _ hkK
  rw [hcon] at hmem
  exact hjne (Ideal.mem_bot.mp hmem)

end DartLean
