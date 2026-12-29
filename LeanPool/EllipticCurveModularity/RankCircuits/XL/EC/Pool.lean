/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Ore

/-! # Points on y^2 = x(x+16)(x+25) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

variable {K : Type} [Field K]

/-- The predicate that `x` is one of `-25`, `-20`, `-16`, `0` or `20`. -/
def Bank (x : K) : Prop :=
  x = -25 ∨ x = -20 ∨ x = -16 ∨ x = 0 ∨ x = 20

/-- The predicate that `x` is `-10+6d` or `50+30d` for some square root `d` of 5. -/
def Isle (x : K) : Prop :=
  ∃ d : K, d ^ 2 = 5 ∧ (x = -10+6*d ∨ x = 50+30*d)

/-- The hypothesis classifying abscissas of points on `y^2 = x(x+16)(x+25)` over fields with a
`Gold` structure. -/
class LowTide : Prop where
  pool {K : Type} [Field K] [CharZero K] (G : Gold K) (x y : K)
    (e : y ^ 2 = x*(x+16)*(x+25)) : Bank x ∨ Isle x

variable [CharZero K] (G : Gold K)
include G

lemma fracture {x : K} (h : Isle x) (z : K) (k : z ^ 2 = x + 25) : False := by
  let w := z * G.turn z
  have ww : G.turn w = w := by rw [show w = _ from rfl,map_mul,G.twice,mul_comm]
  have ws : w ^ 2 = (x+25)*(G.turn x + 25) := by
    dsimp [w]
    rw [mul_pow, ← map_pow,k,map_add,map_ofNat]
  obtain ⟨d,r,h⟩ := h
  have or : w = 3*d ∨ w = -(3*d) ∨ w = 15*d ∨ w = -(15*d) := by
    rcases h with rfl|rfl <;>
      rw [map_add,map_mul,G.flipRoot r] at ws
    · rw [map_neg,map_ofNat,map_ofNat] at ws
      kron_ideal [ws,r]
    · rw [map_ofNat,map_ofNat] at ws
      kron_ideal [ws,r]
  rcases or with e|e|e|e <;>
    simp only [e,map_neg,map_mul,map_ofNat,G.flipRoot r] at ww <;>
    kron_ideal [ww,r]

end OAI.NumberTheory.RankCircuits.XL.EC
