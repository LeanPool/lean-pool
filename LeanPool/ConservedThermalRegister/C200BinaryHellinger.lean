/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.BinaryConcavity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Sharp square-root overlap bound for binary posterior entropy in bits -/

@[expose] public section

namespace C200.Physical
open U3 Real Set
private noncomputable def profile (t : ℝ) : ℝ := (1 + t ^ 2) / t * Real.log (1 + t ^ 2) - 2 * t *
  Real.log t
private theorem slope {t : ℝ} (ht : 0 < t) :
    HasDerivAt profile (((t ^ 2 - 1) / t ^ 2) * Real.log (1 + t ^ 2) - 2 * Real.log t) t := by
  let f := fun v : ℝ => 1 + v ^ 2
  have hf : HasDerivAt f (2 * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_add 1) using 1 <;> simp [f]
  have fpos : 0 < f t := by dsimp [f]; positivity
  have h := ((hf.div (hasDerivAt_id t) ht.ne').mul (hf.log fpos.ne')).sub (((hasDerivAt_id
    t).const_mul 2).mul (Real.hasDerivAt_log ht.ne'))
  convert h using 1
  · rfl
  change _ = ((2 * t * t - (1 + t ^ 2) * 1) / t ^ 2) * Real.log (1 + t ^ 2) + ((1 + t ^ 2) / t) *
    (2 * t / (1 + t ^ 2)) - (2 * 1 * Real.log t + (2 * t) * t⁻¹)
  field_simp [ht.ne', (by positivity : 0 < (1 : ℝ) + t ^ 2).ne']; ring
private theorem profile_mono : MonotoneOn profile (Ioc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc ..)
  · exact fun t h => (slope h.1).continuousAt.continuousWithinAt
  · exact fun t h => (slope (interior_subset h).1).differentiableAt.differentiableWithinAt
  · intro t h; obtain ⟨hp, hu⟩ := interior_subset h
    rw [(slope hp).deriv]
    have xp : 0 < t ^ 2 := by positivity
    have xu : t ^ 2 ≤ 1 := by nlinarith
    have a := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 : ℝ) + t ^ 2)
    have b := Real.log_le_sub_one_of_pos xp
    have q := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr xu)
    have v := mul_le_mul_of_nonneg_left b xp.le
    rw [Real.log_pow] at v; push_cast at v
    apply (mul_nonneg_iff_of_pos_right xp).mp
    field_simp [hp.ne']; nlinarith only [q, v]
private theorem ratio {t : ℝ} (hp : 0 < t) (hu : t ≤ 1) : binaryFiber (t ^ 2) 1 ≤ 2 * t := by
  have e := profile_mono (show t∈Ioc 0 1 from ⟨hp, hu⟩) (show (1 : ℝ)∈Ioc 0 1 from ⟨by
    norm_num, le_rfl⟩) hu
  have q := mul_le_mul_of_nonneg_right e hp.le
  simp only [profile, one_pow, one_add_one_eq_two, div_one, Real.log_one, mul_zero, sub_zero] at q
  field_simp [hp.ne'] at q
  unfold binaryFiber bitTerm Real.negMulLog
  rw [Real.log_pow]
  simp only [Real.log_one, mul_zero, zero_div, add_zero, Nat.cast_ofNat]
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [←sub_div, div_le_iff₀ l, add_comm (t ^ 2) 1]
  linarith only [q]
/-- Sharp, homogeneous H₂ ≤ 2√(xy) on the unnormalized pair. Equality is attained at equal
masses; there is no multiplicative constant lost when the report overlap tensorizes. -/
theorem binaryFiber_sqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : binaryFiber x y ≤ 2 * Real.sqrt (x
  * y) := by
  wlog hxy : x ≤ y generalizing x y
  · have t := this y x hy hx (le_of_not_ge hxy)
    simpa only [binaryFiber, add_comm (bitTerm y) (bitTerm x), add_comm y x, mul_comm y x] using t
  by_cases eq : x = 0
  · simp [eq, binaryFiber, bitTerm]
  have xp : 0 < x := lt_of_le_of_ne hx (Ne.symm eq)
  have yp : 0 < y := xp.trans_le hxy
  let t := Real.sqrt (x / y)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos xp yp)
  have ts : t ^ 2 = x / y := Real.sq_sqrt (div_nonneg hx hy)
  have tu : t ≤ 1 := by have e : x / y ≤ 1 := (div_le_one yp).mpr hxy; nlinarith
  have mul : y * t ^ 2 = x := by rw [ts]; field_simp
  have hs : y * t = Real.sqrt (x * y) := by
    have e := Real.sq_sqrt (mul_nonneg hx hy); have nn := Real.sqrt_nonneg (x * y)
    have b : 0 ≤ y * t := mul_nonneg hy ht.le; nlinarith only [mul, e, nn, b,
      sq_nonneg (y * t - Real.sqrt (x * y)), congrArg (fun v : ℝ => v * y) mul]
  calc binaryFiber x y = y * binaryFiber (t ^ 2) 1 := by rw [←binaryFiber_scale, mul, mul_one]
       _ ≤ y * (2 * t) := mul_le_mul_of_nonneg_left (ratio ht tu) hy
       _ = 2 * Real.sqrt (x * y) := by rw [←hs]; ring
end C200.Physical
