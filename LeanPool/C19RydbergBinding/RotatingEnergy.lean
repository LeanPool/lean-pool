/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic

/-! # Energy estimates in the native rotating frame -/

@[expose] public section

namespace Rydberg.RotatingEnergy

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Real bilinear form used for the rotating-frame energy. -/
abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

/-- Average of two adjacent profile layers. -/
def midpoint (x y : E) : E := (2 : ℝ)⁻¹ • (x + y)

/-- Quadratic energy of a pair of layers of the rotating recurrence. -/
def energy (clock stiffness : Form E) (x y : E) : ℝ :=
  clock (y - x) (y - x) + stiffness y x

/-- The skew part of the core phase in the centered update cancels
when paired with the two-layer displacement. -/
theorem centered_work (clock skew stiffness : Form E) (force : E →ₗ[ℝ] ℝ)
    (clockSymm : ∀ a b, clock a b = clock b a)
    (stiffnessSymm : ∀ a b, stiffness a b = stiffness b a)
    (skewSelf : ∀ a, skew a a = 0) (x y z : E)
    (step : ∀ t, clock ((z - y) - (y - x)) t + skew (z - x) t + stiffness y t = force t) :
    energy clock stiffness y z - energy clock stiffness x y = force (z - x) := by
  have jump : z - x = (z - y) + (y - x) := by abel
  have velocity : clock ((z - y) - (y - x)) (z - x) =
      clock (z - y) (z - y) - clock (y - x) (y - x) := by
    rw [show clock ((z - y) - (y - x)) (z - x) =
      clock ((z - y) - (y - x)) ((z - y) + (y - x)) from congrArg _ jump]
    have cross := clockSymm (y - x) (z - y)
    simp only [map_sub, LinearMap.sub_apply] at cross
    simp only [map_sub, map_add, LinearMap.sub_apply]
    linarith only [cross]
  have load : stiffness y (z - x) = stiffness z y - stiffness y x := by
    rw [map_sub, stiffnessSymm y z]
  have work := step (z - x)
  rw [velocity, skewSelf, load] at work
  unfold energy
  linarith only [work]

theorem split_energy (clock stiffness : Form E) (x y : E)
    (symm : ∀ a b, stiffness a b = stiffness b a) :
    energy clock stiffness x y =
      clock (y - x) (y - x) - stiffness (y - x) (y - x) / 4 +
        stiffness (midpoint x y) (midpoint x y) := by
  simp only [energy, midpoint, map_sub, map_smul, map_add, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply]
  rw [symm x y]
  ring

theorem energy_coercive (clock stiffness : Form E) (η : ℝ) (x y : E)
    (symm : ∀ a b, stiffness a b = stiffness b a)
    (cfl : ∀ a, stiffness a a ≤ 4 * (1 - η) * clock a a) :
    η * clock (y - x) (y - x) + stiffness (midpoint x y) (midpoint x y)
      ≤ energy clock stiffness x y := by
  rw [split_energy clock stiffness x y symm]
  nlinarith only [cfl (y - x)]

/-- A change in the stiffness between adjacent layers can be charged
to the old energy if its quadratic form varies relatively. -/
theorem coefficient_change (clock stiffness next : Form E) (η δ : ℝ) (x y : E)
    (hη : 0 < η) (ηone : η ≤ 1) (hδ : 0 ≤ δ)
    (symm : ∀ a b, stiffness a b = stiffness b a)
    (nextSymm : ∀ a b, next a b = next b a)
    (clockPositive : ∀ a, 0 ≤ clock a a)
    (positive : ∀ a, 0 ≤ stiffness a a)
    (cfl : ∀ a, stiffness a a ≤ 4 * (1 - η) * clock a a)
    (variation : ∀ a, |next a a - stiffness a a| ≤ δ * stiffness a a) :
    energy clock next x y ≤ (1 + δ / η) * energy clock stiffness x y := by
  have m := (abs_le.mp (variation (midpoint x y))).2
  have d := (abs_le.mp (variation (y - x))).1
  have difference : energy clock next x y - energy clock stiffness x y ≤
      δ * (stiffness (midpoint x y) (midpoint x y) + stiffness (y - x) (y - x) / 4) := by
    rw [split_energy clock next x y nextSymm, split_energy clock stiffness x y symm]
    nlinarith only [m, d]
  have bound : η * (stiffness (midpoint x y) (midpoint x y) + stiffness (y - x) (y - x) / 4)
      ≤ energy clock stiffness x y := by
    have hm := mul_nonneg (sub_nonneg.mpr ηone) (positive (midpoint x y))
    have hd : stiffness (y - x) (y - x) ≤ 4 * clock (y - x) (y - x) := by
      nlinarith only [cfl (y - x), mul_nonneg hη.le (clockPositive (y - x))]
    have hscaled := mul_le_mul_of_nonneg_left hd hη.le
    nlinarith only [energy_coercive clock stiffness η x y symm cfl, hm, hscaled]
  have divided := (le_div_iff₀ hη).2 (by simpa only [mul_comm η] using bound)
  have hmul := mul_le_mul_of_nonneg_left divided hδ
  calc
    energy clock next x y ≤ energy clock stiffness x y +
        δ * (stiffness (midpoint x y) (midpoint x y) + stiffness (y - x) (y - x) / 4) := by linarith
    _ ≤ energy clock stiffness x y + δ * (energy clock stiffness x y / η) :=
      add_le_add_right hmul _
    _ = (1 + δ / η) * energy clock stiffness x y := by ring

/-- Pairing a force against the two velocities allows a root-energy
estimate. It accumulates the force itself rather than its square
divided by a vanishing mass gap. -/
theorem forced_root_step (clock skew stiffness : Form E) (force : E →ₗ[ℝ] ℝ)
    (η r : ℝ) (x y z : E) (hη : 0 < η) (hr : 0 ≤ r)
    (clockSymm : ∀ a b, clock a b = clock b a)
    (symm : ∀ a b, stiffness a b = stiffness b a)
    (skewSelf : ∀ a, skew a a = 0)
    (clockPositive : ∀ a, 0 ≤ clock a a)
    (positive : ∀ a, 0 ≤ stiffness a a)
    (cfl : ∀ a, stiffness a a ≤ 4 * (1 - η) * clock a a)
    (forceBound : ∀ a, |force a| ≤ r * Real.sqrt (clock a a))
    (step : ∀ t, clock ((z - y) - (y - x)) t + skew (z - x) t + stiffness y t = force t) :
    Real.sqrt (energy clock stiffness y z) ≤ Real.sqrt (energy clock stiffness x y)+
      r / Real.sqrt η := by
  have lower (a b : E) : η * clock (b - a) (b - a) ≤ energy clock stiffness a b :=
    (le_add_of_nonneg_right (positive (midpoint a b))).trans
      (energy_coercive clock stiffness η a b symm cfl)
  have pos (a b : E) : 0 ≤ energy clock stiffness a b :=
    (mul_nonneg hη.le (clockPositive (b - a))).trans (lower a b)
  have ηroot : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have velocity (a b : E) : Real.sqrt (clock (b - a) (b - a)) ≤
      Real.sqrt (energy clock stiffness a b) / Real.sqrt η := by
    apply (le_div_iff₀ ηroot).2
    have h := Real.sqrt_le_sqrt (lower a b)
    rw [Real.sqrt_mul hη.le] at h
    simpa only [mul_comm (Real.sqrt η)] using h
  have work := centered_work clock skew stiffness force clockSymm symm skewSelf x y z step
  rw [show z - x = (z - y) + (y - x) by abel, map_add] at work
  have force_le (a b : E) : force (b - a) ≤
      r * (Real.sqrt (energy clock stiffness a b) / Real.sqrt η) :=
    ((le_abs_self _).trans (forceBound _)).trans
      (mul_le_mul_of_nonneg_left (velocity a b) hr)
  have hdiff :
      (Real.sqrt (energy clock stiffness y z)) ^ 2 -
        (Real.sqrt (energy clock stiffness x y)) ^ 2 ≤
      (r / Real.sqrt η) * (Real.sqrt (energy clock stiffness y z) +
        Real.sqrt (energy clock stiffness x y)) := by
    rw [Real.sq_sqrt (pos y z), Real.sq_sqrt (pos x y)]
    rw [work]
    calc
      _ ≤ r * (Real.sqrt (energy clock stiffness y z) / Real.sqrt η) +
          r * (Real.sqrt (energy clock stiffness x y) / Real.sqrt η) :=
        add_le_add (force_le y z) (force_le x y)
      _ = _ := by ring
  by_contra! tooLarge
  have posSum : 0 < Real.sqrt (energy clock stiffness y z) +
      Real.sqrt (energy clock stiffness x y) := by
    have h := Real.sqrt_nonneg (energy clock stiffness x y)
    have hr' := div_nonneg hr ηroot.le
    linarith
  have grow := mul_pos (show 0 < Real.sqrt (energy clock stiffness y z) -
      Real.sqrt (energy clock stiffness x y) - r / Real.sqrt η by linarith) posSum
  nlinarith only [hdiff, grow]

/-- A cubic-in-source one-step error remains small over the
inverse-square binding interval when the coefficient drift has
the same cubic bound. -/
theorem accumulate_on_binding_interval (f : ℕ → ℝ) (s T drift drive : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ drift) (hf : 0 ≤ drive)
    (start : f 0 = 0)
    (step : ∀ n, f (n + 1) ≤ (1 + drift * s ^ 3) * f n + drive * s ^ 3)
    (N : ℕ) (interval : (N : ℝ) * s ^ 2 ≤ T) :
    f N ≤ drive * T * s * Real.exp (drift * T * s) := by
  let a := 1 + drift * s ^ 3
  let b := drive * s ^ 3
  have ha : 1 ≤ a := le_add_of_nonneg_right (mul_nonneg hd (pow_nonneg hs _))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have each : ∀ n : ℕ, f n ≤ (n : ℝ) * b * a ^ n := by
    intro n
    induction n with
    | zero => simp [start]
    | succ n ih =>
      calc
        f (n + 1) ≤ a * (f n) + b := step n
        _ ≤ a * ((n : ℝ) * b * a ^ n) + b :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih (zero_le_one.trans ha)) _
        _ ≤ a * ((n : ℝ) * b * a ^ n) + b * a ^ (n + 1) := by
          apply add_le_add_right
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left (show 1 ≤ a ^ (n + 1) from one_le_pow₀ ha) hb)
        _ = (↑(n + 1) : ℝ) * b * a ^ (n + 1) := by rw [pow_succ, Nat.cast_succ]; ring
  have time : (N : ℝ) * s ^ 3 ≤ T * s := by
    nlinarith only [mul_le_mul_of_nonneg_right interval hs]
  have driftTime : (N : ℝ) * (drift * s ^ 3) ≤ drift * T * s := by
    nlinarith only [mul_le_mul_of_nonneg_left time hd]
  have aExp : a ≤ Real.exp (drift * s ^ 3) := by
    simpa [a, add_comm] using Real.add_one_le_exp (drift * s ^ 3)
  have expBound : a ^ N ≤ Real.exp (drift * T * s) := by
    calc
      _ ≤ Real.exp (drift * s ^ 3) ^ N := pow_le_pow_left₀ (zero_le_one.trans ha) aExp _
      _ = Real.exp ((N : ℝ) * (drift * s ^ 3)) := by rw [Real.exp_natCast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr driftTime
  have impulse : (N : ℝ) * b ≤ drive * T * s := by
    dsimp [b]
    nlinarith only [mul_le_mul_of_nonneg_left time hf]
  exact (each N).trans (mul_le_mul impulse expBound (pow_nonneg (zero_le_one.trans ha) _)
    ((by positivity : 0 ≤ (N : ℝ) * b).trans impulse))

end
end Rydberg.RotatingEnergy
