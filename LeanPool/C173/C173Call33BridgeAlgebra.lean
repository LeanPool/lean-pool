/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Init.Grind
public import Init.Grind.Ordered.Field

/-! # Thin algebra for the C173 native moving-quadratic bridge

The independent Brownian increment law, measure integrals and stochastic
limits are separate; only their scalar scale/sign algebra is proved here.
-/

@[expose] public section

namespace C173.Call33
open Lean.Grind Std

variable {R : Type} [CommRing R]

/-- Undo the normalization of the difference of two unit Brownian drivers.
The edge-square compensator on the native scale is two elapsed times. -/
theorem edge_center_unscale (zi zl invSqrtTwo h : R)
    (hc : 2*invSqrtTwo^2 = 1) :
    (zi-zl)^2-2*h = 2*((invSqrtTwo*(zi-zl))^2-h) := by
  have he := congrArg (fun w : R => w*(zi-zl)^2) hc
  grind

/-- The square of the unnormalized weighted edge sum costs a factor four.
If the unit Brownian centered variance is 2 times the weighted time-square
sum, the literal edge variance is 8 times that sum. -/
theorem edge_variance_unscale (rawVariance unitVariance timeSquareSum : R)
    (hu : unitVariance = 2*timeSquareSum) (hraw : rawVariance = 4*unitVariance) :
    rawVariance = 8*timeSquareSum := by
  grind

/-- Difference of the full and homogeneous cubic row logs at the same
active cell. Values D and C are already divided by the site-noise scale.
The extra cross term is negative with coefficient h, not h/2. -/
theorem row_log_difference (D C h z half : R) (hhalf : 2*half=1) :
    (-(D+C)*z-half*h*(D+C)^2) - (-C*z-half*h*C^2) =
      -D*z - half*h*D^2 - h*D*C := by
  have hc := congrArg (fun z : R => z*h*D*C) hhalf
  grind

/-- Doubling the height in the Gaussian row produces the exact variance
factor in the square of the grid weight, with no remaining raw increment. -/
theorem doubled_log_difference (θ z h half : R) (hhalf : 2*half=1) :
    2*(θ*z-half*h*θ^2) - (2*θ*z-half*h*(2*θ)^2) = h*θ^2 := by
  have hc := congrArg (fun z : R => z*h*θ^2) hhalf
  grind

/-- Advance the density-square identity through one cell starting from
the normalized doubled Gibbs factor, not from the first Gibbs factor. -/
theorem doubled_grid_cell_step (q q₂ M E L L₂ e : R)
    (hq : q^2=M*q₂*E) (hL : L^2=L₂*e) :
    (q*L)^2=M*(q₂*L₂)*(E*e) := by
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Absorbing the mesh into the positive square-error budget on
a grid cell; this is useful after the edge variance is read back. -/
theorem mesh_square (h δ : R) (hh : 0 ≤ h) (hm : h ≤ δ) : h^2 ≤ δ*h := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right hm hh
  grind

end C173.Call33
