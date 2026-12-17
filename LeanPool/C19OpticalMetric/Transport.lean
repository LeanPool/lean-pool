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

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Relative phase on lattice links -/

@[expose] public section
namespace LeanMetric.Transport
open Filter Topology
noncomputable section

/-- A relative matter phase on a link after n updates. -/
theorem linkPhase {b c : ℝ → ℝ} {u v : ℝ} (n : ℕ) (same : b 0 = c 0)
    (db : HasDerivAt b u 0) (dc : HasDerivAt c v 0) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * n * ((b s - c s : ℝ) : ℂ)))
      (Complex.I * n * ((u - v : ℝ) : ℂ)) 0 := by
  simpa [same] using! (((db.sub dc).ofReal_comp.const_mul (Complex.I * n)).cexp)

/-- Multiplication by a position-dependent phase on the whole wedge.
Gauge out the common phase at the receiving site before summing. -/
theorem rotateEdge (r p U F e a : ℂ) (he : star e * e = 1) :
    star e * (a - e * (p * F - r * U)) = star e * a - p * F + r * U := by
  rw [mul_sub, ← mul_assoc, he]
  ring

/-- Conditional transport identity. t is elapsed time, g the transverse
profile gradient along the incident ray. The local canonical momentum
contains an endpoint term from the gradient of the matter phase. -/
theorem bulkImpulse {p g : ℝ → ℝ} {t L w d y : ℝ}
    (dg : HasDerivAt g y t)
    (dp : HasDerivAt p (-L + t * w * d * y) t) :
    HasDerivAt (fun s => p s - s * w * d * g s) (-L - w * d * g t) t := by
  have e := dp.sub ((((hasDerivAt_id' t).mul_const w).mul_const d).mul dg)
  convert e using 1
  ring

/-- The locked matter rest load cancels against the time rotation,
leaving the spatial share W/H in the bulk equation. -/
theorem phaseSplit (m T U W H a d flux : ℝ) (hm : m = d * a) :
    m * U ^ 2 + flux + d * (W / H * T - a * U ^ 2) = flux + d * W / H * T := by
  rw [hm]
  ring

/-- Differentiate the normalized two by two characteristic polynomial
when the wedge contribution alone is multiplied by s. -/
theorem wedgeWeight {f : ℝ → ℝ} {w y z : ℝ} (df : HasDerivAt f w 1)
    (root : ∀ᶠ s in 𝓝 (1 : ℝ), f s ^ 2 - (1 + s * (y + z)) * f s + s * y = 0) :
    (2 * f 1 - (1 + y + z)) * w = (y + z) * f 1 - y := by
  have d := (((df.pow 2).sub ((((hasDerivAt_id' (1:ℝ)).mul_const
    (y+z)).const_add 1).mul df)).add ((hasDerivAt_id' (1:ℝ)).mul_const y))
  have e := d.unique ((hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq root)
  norm_num at e
  linarith

/-- The difference of the two slow-limit accelerations is proportional
to the residual below. A common positive multiplier cannot change its zero. -/
theorem crossing {x z l f u v : ℝ} (roots : l + f = 1 + x + z) (sep : l < f)
    (low : (2 * l - (1 + x + z)) * u = (x + z) * l - x)
    (high : (2 * f - (1 + x + z)) * v = (x + z) * f - x) :
    u = v ↔ (x + z) ^ 2 - x + z = 0 := by
  have h : (f-l)*(v-u) = (x+z)^2-x+z := by
    linear_combination high + low + (-u-v+x+z) * roots
  rw [← h, mul_eq_zero, or_iff_right (sub_ne_zero.mpr sep.ne'), sub_eq_zero, eq_comm]

/-- A single static isotropic geodesic fit has the same slope for both
speed-normalized turns in a right neighborhood of rest. -/
theorem commonSlope {f g : ℝ → ℝ} {a b : ℝ}
    (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0)
    (fit : ∀ᶠ x in 𝓝[≥] (0 : ℝ), f x = g x) : a = b := by
  have u : UniqueDiffWithinAt ℝ (Set.Ici (0:ℝ)) 0 := uniqueDiffOn_Ici 0 0 le_rfl
  have e : HasDerivWithinAt f b (Set.Ici 0) 0 :=
    dg.hasDerivWithinAt.congr_of_eventuallyEq_of_mem fit le_rfl
  exact (df.hasDerivWithinAt.derivWithin u).symm.trans (e.derivWithin u)

end
end LeanMetric.Transport
