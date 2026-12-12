/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- This file extracts shared coefficient definitions from the duality proof.

module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Defs

/-!
# Cauchy–Schwarz coefficients for half-stability

The one-line coefficients are used for the symmetric comparison in Check 1.
The paired coefficients are used to combine the two section bounds in Check 4.
-/

@[expose] public section

namespace YuHalf.Profile

open YuHalf.Kernel

/-- Constant term in the auxiliary Cauchy–Schwarz polynomial. -/
noncomputable def csConstant (mu lam t : ℝ) : ℝ :=
  Real.sqrt (mu / lam) * Real.sqrt (1 - t ^ 2)

/-- Linear coefficient of the auxiliary Cauchy–Schwarz polynomial. -/
noncomputable def csC1 (al mu lam t s : ℝ) : ℝ :=
  1 / 2 - al * (1 - t) / (2 * lam) - (s / (4 * cLReal)) * csConstant mu lam t

/-- Quadratic coefficient of the auxiliary Cauchy–Schwarz polynomial. -/
noncomputable def csC2 (al mu lam t s : ℝ) : ℝ :=
  1 / 2 - (1 - al) * (1 - t) / (2 * lam) + (s / (4 * cLReal)) * csConstant mu lam t

end YuHalf.Profile

namespace YuHalf.Duality

open YuHalf.Cert.KernelEval YuHalf.Profile

/-- First coefficient of the Cauchy–Schwarz estimate for this band. -/
noncomputable def csA (b : BandSpec) (t1 t2 s : ℝ) : ℝ :=
  Real.sqrt (csC1 b.alR b.muR b.lamR t1 s * csC2 b.alR b.muR b.lamR t2 s)

/-- Second coefficient of the Cauchy–Schwarz estimate for this band. -/
noncomputable def csB (b : BandSpec) (t1 t2 s : ℝ) : ℝ :=
  Real.sqrt (csC2 b.alR b.muR b.lamR t1 s * csC1 b.alR b.muR b.lamR t2 s)

/-- Band-specific specialization of the constant term used in Check 4. -/
noncomputable def csBandConstant (b : BandSpec) (t1 t2 : ℝ) : ℝ :=
  Real.sqrt (csConstant b.muR b.lamR t1 * csConstant b.muR b.lamR t2)

end YuHalf.Duality
