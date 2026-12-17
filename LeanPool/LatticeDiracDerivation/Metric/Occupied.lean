/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Clock
public import LeanPool.LatticeDiracDerivation.Metric.Joint

/-! # Readings relative to an occupied reference state -/

@[expose] public section
namespace LeanMetric.Occupied
open Filter Topology
noncomputable section

/-- Normalize each of the two distinct readings by its own reference.
The radius dent d leaves the product equal to (1-d)^2. -/
theorem normalizedProduct {r d l f A B x z p : ℝ}
    (ref : l * f = clock r ^ 2) (hr : r ≠ 0)
    (xz : x ≠ z)
    (low : leading (limitingRotor A) (limitingRotor B) (r * (1 - d)) p x = 0)
    (high : leading (limitingRotor A) (limitingRotor B) (r * (1 - d)) p z = 0) :
    (2 * Real.sqrt B * x / l) * (2 * Real.sqrt A * z / f) = (1 - d) ^ 2 := by
  rw [div_mul_div_comm, jointClock xz low high, ref]
  unfold clock
  field_simp

/-- A and B below denote the two spatial readings divided by their
respective reference values. The intercepts are minus half the derivatives. -/
theorem interceptSum {A B : ℝ → ℝ} {i j : ℝ}
    (da : HasDerivAt A (-2 * i) 0) (db : HasDerivAt B (-2 * j) 0)
    (a : A 0 = 1) (b : B 0 = 1)
    (curve : ∀ᶠ d in 𝓝 (0 : ℝ), A d * B d = (1 - d) ^ 2) : i + j = 1 := by
  have e := (da.mul db).unique
    ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).congr_of_eventuallyEq curve)
  rw [a,b] at e
  norm_num at e
  linarith

/-- A single affine bending law has a common intercept. Allow even a
different mass slope in each branch. Two distinct kinetic ratios per
branch still determine its intercept. -/
theorem sameIntercept {i j g h k a b c d m : ℝ} (ab : a ≠ b) (cd : c ≠ d)
    (one : k + m * a = i + g * a) (two : k + m * b = i + g * b)
    (three : k + m * c = j + h * c) (four : k + m * d = j + h * d) : i = j := by
  have l : (a-b)*(m-g) = 0 := by linear_combination one-two
  have r : (c-d)*(m-h) = 0 := by linear_combination three-four
  have u := sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr ab))
  have v := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr cd))
  subst g
  subst h
  linarith

/-- Conditional exclusion for the normalized limiting shells. Positivity
of the upper fractional stiffness derivative is checked separately. -/
theorem obstruction {A B : ℝ → ℝ} {i j g h a b c d : ℝ}
    (da : HasDerivAt A (-2 * i) 0) (db : HasDerivAt B (-2 * j) 0)
    (a0 : A 0 = 1) (b0 : B 0 = 1)
    (curve : ∀ᶠ x in 𝓝 (0 : ℝ), A x * B x = (1 - x) ^ 2)
    (upper : 0 < -2 * j) (ab : a ≠ b) (cd : c ≠ d) :
    ¬ ∃ k m : ℝ, k + m * a = i + g * a ∧ k + m * b = i + g * b ∧
      k + m * c = j + h * c ∧ k + m * d = j + h * d := by
  rintro ⟨k,m,one,two,three,four⟩
  linarith [interceptSum da db a0 b0 curve, sameIntercept ab cd one two three four]

end
end LeanMetric.Occupied
