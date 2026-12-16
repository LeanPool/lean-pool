/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RootExpansion
public import LeanPool.EffectiveBGT.RelativeTrap
public import LeanPool.EffectiveBGT.RelativeVolume

/-! Scale separation between the two simultaneous refinements. The first
one needs length enough for a small relative increment. The second pays
for all padded product tests. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {u B J U : ℕ}

/-- A polynomial exponent that dominates the costs of the padded product tests. -/
def logarithmicRoomExponent : Nat := 30000000

theorem log_room (lo : 2 ^ 32 ≤ u) : u ^ logarithmicRoomExponent ≤ 2 ^ u := by
  have large := Nat.le_log_of_pow_le (by decide : 1 < 2) lo
  have aux (i : ℕ) (hi : 32 ≤ i) : (i + 1) * logarithmicRoomExponent ≤ 2 ^ i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      have step : i + 1 + 1 ≤ (i + 1) * 2 := by omega
      exact (Nat.mul_le_mul_right logarithmicRoomExponent step).trans
        (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right 2 ih)
  have p := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  apply (Nat.pow_le_pow_left p.le _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((aux _ large).trans
    (Nat.pow_log_le_self _ ((lt_of_lt_of_le (by decide : 0 < 2 ^ 32) lo).ne')))

/-- The numerical relations between the scaling parameters of the two root constructions. -/
structure Scales (u B J U : ℕ) : Prop where
  first : Size u
  second : Size U
  pos : 0 < B
  loss : u ^ 2 + u ^ longRootLossExponent ≤ B
  net : B ≤ U
  outer : 800 * (B + 1) ≤ J
  increment : 2 * (1 + B * (4 * U ^ 3420) * (3 * J)) ≤ 2 ^ u
  inner : ((2 ^ B) ^ slabExponent + 1) ^ (B + 1) ≤ 2 ^ U

theorem scales (lo : 2 ^ 32 ≤ u) : Scales u (u ^ 3502) (u ^ 3503) (u ^ 7006) := by
  have h : Size u := ⟨(by decide : 10000 ≤ 2 ^ 32).trans lo⟩
  have up := h.pos
  have bp := pow_pos up 3502
  refine ⟨h, ⟨h.lower.trans (h.le_pow _ (by decide))⟩, bp, h.sum_pow (by decide) (by decide),
    h.pow (by decide),?_,?_,?_⟩
  · have := h.grow_nat (by decide : 3502 < 3503)
    omega
  · let i := 3502 + 7006 * 3420 + 3503
    have e : 2 * (1 + u ^ 3502 * (4 * (u ^ 7006) ^ 3420) * (3 * u ^ 3503)) = 2 + 24 * u ^ i := by
      unfold i
      rw [pow_add, pow_add, pow_mul]
      ring
    rw [e]
    have p := pow_pos up i
    have g := h.grow_nat (show i < logarithmicRoomExponent by unfold i; decide)
    exact le_trans (by omega) (log_room lo)
  have a : (2 ^ (u ^ 3502)) ^ slabExponent + 1 ≤ 2 ^ (u ^ 3502 * (slabExponent + 1)) := by
    rw [← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
    have q := Nat.mul_le_mul_left (2 ^ (u ^ 3502 * slabExponent)) (show 2 ≤ 2 ^ (u ^ 3502) by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ u ^ 3502 from bp))
    have p : 0 < 2 ^ (u ^ 3502 * slabExponent) := by positivity
    omega
  apply (Nat.pow_le_pow_left a _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have b := h.grow_nat (by decide : 3502 < 3503)
  rw [show 7006=3503 + 3503 by decide, pow_add]
  exact Nat.mul_le_mul (by change u ^ 3502 * 2501 ≤ _; omega) (by omega)

end BGT.Root
